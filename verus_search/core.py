"""Persistent evidence and strict Verus/AST-checking primitives."""

from collections import Counter
import difflib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import signal
import subprocess


def read_jsonl(path):
    with open(path) as stream:
        return [json.loads(line) for line in stream if line.strip()]


def write_jsonl(path, rows):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as stream:
        for row in rows:
            stream.write(json.dumps(row, ensure_ascii=True) + "\n")


def save_json(path, value):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2) + "\n")


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def file_digest(path):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def command(args, timeout=60, env=None):
    if timeout <= 0:
        return {"returncode": None, "stdout": "", "stderr": "Subprocess deadline reached",
                "timeout": True}
    proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, env=env, start_new_session=True)
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
        return {"returncode": proc.returncode, "stdout": stdout, "stderr": stderr}
    except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
        # Verus spawns Z3: killing just the parent would leak solver work.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = proc.communicate()
        if isinstance(error, KeyboardInterrupt):
            raise
        return {"returncode": None, "stdout": stdout, "stderr": stderr, "timeout": True}


ATTRIBUTE = r"#\s*\[[^\]]*\]"
# A macro invocation is a (possibly qualified) name, `!`, then a delimiter. Rust keywords
# cannot name macros, so `if !(x)` is negation; `a != b` and `!x` have no delimiter.
RUST_KEYWORDS = ("as|break|const|continue|crate|dyn|else|enum|extern|fn|for|if|impl|in|let|"
                 "loop|match|mod|move|mut|pub|ref|return|self|Self|static|struct|super|trait|"
                 "type|unsafe|use|where|while")
MACRO = (r"\b((?:\w+\s*::\s*)*(?!(?:" + RUST_KEYWORDS + r")\b)\w+)\s*!\s*[(\[{]")


def normalize(match):
    """Attributes compare as written; macro names compare as `name!` without spacing."""
    return re.sub(r"\s+", "", match) + ("" if match.startswith("#") else "!")


def guard(original, candidate, binary, timeout):
    before, after = Path(original).read_text(), Path(candidate).read_text()
    risky = re.compile(
        r"\b(?:assume|admit|axiom|external_body|external|unsafe|proof_from_false|"
        r"assume_specification|cfg|include|include_str|include_bytes|unimplemented|"
        r"todo|panic|exec_allows_no_decreases_clause)\b"
    )
    added = [line[2:] for line in difflib.ndiff(before.splitlines(), after.splitlines())
             if line.startswith("+ ")]
    if any(risky.search(line) for line in added):
        return {"status": "rejected", "stderr": "New trusted construct or bypass"}
    for pattern, permitted in (
        (ATTRIBUTE, {"#[trigger]"}),
        (MACRO, {
            "seq!", "set!", "map!", "multiset!",
            "vstd::seq!", "vstd::set!", "vstd::map!", "vstd::multiset!",
        }),
    ):
        old = Counter(normalize(m) for m in re.findall(pattern, before))
        new = Counter(normalize(m) for m in re.findall(pattern, after))
        for allowed in permitted:
            new.pop(allowed, None)
            old.pop(allowed, None)
        if new - old:
            return {"status": "rejected", "stderr": "New unreviewed attribute or macro"}
    result = command([binary, "additions", str(original), str(candidate)], timeout)
    result["status"] = ("accepted" if result["returncode"] == 0 else
                        "parse_error" if result["stderr"].startswith("Parse error:") else "rejected")
    return result


def verify(config, row, path, timeout=None):
    suite = row["suite"].removesuffix("-no-lemma")
    settings = config["verifiers"][suite]
    env = {**os.environ, "VERUS_Z3_PATH": str(
        Path(settings["binary"]).resolve().parent / "z3")}
    result = command([settings["binary"], *settings["args"], str(path)],
                     min(config["verify_timeout"], timeout) if timeout is not None
                     else config["verify_timeout"], env=env)
    output = result["stdout"] + result["stderr"]
    summary = re.search(r"verification results::\s*(\d+) verified,\s*(\d+) errors", output)
    if summary is None:
        summary = re.search(r"verification results::\s*verified:\s*(\d+)\s+errors:\s*(\d+)", output)
    result["verified"] = int(summary[1]) if summary else 0
    result["errors"] = int(summary[2]) if summary else None
    if result.get("timeout"):
        result["status"] = "timeout"
    elif result["returncode"] == 0 and summary and result["verified"] > 0 and result["errors"] == 0:
        result["status"] = "verified"
    else:
        result["status"] = "failed"
    return result


def verifier_provenance(config):
    versions = {}
    for suite, settings in config["verifiers"].items():
        result = command([settings["binary"], "--version"])
        if result["returncode"] != 0:
            raise RuntimeError(f"Verifier unavailable: {result}")
        version = (result["stdout"] + result["stderr"]).strip()
        if settings["expected_commit"][:7] not in version:
            raise ValueError(f"{suite}: verifier pin mismatch: {version}")
        z3 = Path(settings["binary"]).resolve().parent / "z3"
        z3_result = command([str(z3), "--version"])
        if (z3_result["returncode"] != 0 or not re.search(
                r"\bZ3 version " + re.escape(config["z3_version"]) + r"(?:\s|$)", z3_result["stdout"])):
            raise ValueError(f"Z3 version mismatch: {z3_result}")
        versions[suite] = {
            "version": version, "binary_sha256": file_digest(settings["binary"]),
            "z3_version": z3_result["stdout"].strip(), "z3_sha256": file_digest(z3),
        }
    return versions


def provenance(config):
    sources = sorted(Path("verus_search").glob("*.py")) + [
        Path("proof-guard/src/main.rs"), Path("proof-guard/Cargo.lock"),
    ]
    return {
        "config": config, "verifiers": verifier_provenance(config),
        "guard_sha256": file_digest(config["guard"]),
        "application_sha256": {str(p): file_digest(p) for p in sources},
        "platform": platform.platform(), "python": platform.python_version(),
    }


def answer_text(text):
    """Final answer after any reasoning; unfinished reasoning is evidence, never code."""
    text = text.strip()
    if "</think>" in text:
        text = text.rsplit("</think>", 1)[1].strip()
    elif "<think>" in text:
        raise ValueError("Unfinished reasoning block; no final answer")
    return text


def code_block(text):
    blocks = re.findall(r"```(?:rust|verus)?[ \t]*\n(.*?)```", text, re.S)
    if not blocks:
        raise ValueError("No fenced code block in the reply")
    return blocks[-1].strip("\n")
