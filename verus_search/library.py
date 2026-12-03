"""Version-matched retrieval of exported vstd contracts, never benchmark proofs."""

from pathlib import Path
import re

from .core import command, file_digest, read_jsonl, save_json, verifier_provenance, write_jsonl


def words(text):
    tokens = set(re.findall(r"[a-z][a-z0-9]*", re.sub(r"([a-z])([A-Z])", r"\1 \2", text).lower()))
    return tokens - {
        "pub", "fn", "proof", "spec", "open", "closed", "requires", "ensures",
        "use", "vstd", "prelude", "main", "let", "true", "false", "int", "nat",
        "self", "forall", "exists", "lemma", "axiom", "to", "is", "of", "as",
        "a", "s", "x", "t", "b", "v", "k", "i",
    }


def build_index(config, out):
    out = Path(out)
    if out.exists():
        raise FileExistsError(out)
    entries, files = [], {}
    versions = verifier_provenance(config)
    for suite, settings in config["verifiers"].items():
        root = Path(settings["binary"]).resolve().parents[2] / "vstd"
        paths = [root / name for name in (
            "seq_lib.rs", "set_lib.rs", "map_lib.rs", "multiset.rs",
            "seq.rs", "set.rs", "map.rs",
        )] + sorted((root / "arithmetic").glob("*.rs"))
        for path in paths:
            result = command([config["guard"], "index", str(path)], config["verify_timeout"])
            if result["returncode"] != 0:
                raise RuntimeError(f"Cannot index {path}: {result['stderr']}")
            files[str(path)] = file_digest(path)
            module = "vstd::" + "::".join(path.relative_to(root).with_suffix("").parts)
            for line in result["stdout"].splitlines():
                scope, signature = line.split("\t", 1)
                match = re.search(r"\bfn\s+(\w+)", signature)
                if not match:
                    raise ValueError(f"Malformed AST entry: {line}")
                entries.append({"suite": suite, "module": module, "scope": scope,
                                "name": match[1], "signature": signature, "file": str(path)})
    out.mkdir(parents=True)
    write_jsonl(out / "entries.jsonl", entries)
    save_json(out / "provenance.json", {
        "files": files, "entries_sha256": file_digest(out / "entries.jsonl"),
        "guard_sha256": file_digest(config["guard"]), "verifiers": versions,
        "policy": "Exported pinned vstd signatures/contracts only; no proof bodies",
    })


class Library:
    def __init__(self, directory, config):
        import json
        directory = Path(directory)
        self.meta = json.loads((directory / "provenance.json").read_text())
        if self.meta["entries_sha256"] != file_digest(directory / "entries.jsonl"):
            raise ValueError("Library index changed")
        if self.meta["guard_sha256"] != file_digest(config["guard"]):
            raise ValueError("Rebuild index after changing the AST parser")
        if self.meta["verifiers"] != verifier_provenance(config):
            raise ValueError("Library/verifier pin mismatch")
        for path, value in self.meta["files"].items():
            if file_digest(path) != value:
                raise ValueError(f"Pinned library changed: {path}")
        self.entries = read_jsonl(directory / "entries.jsonl")
        self.token_sets = [words(e["name"] + " " + e["signature"]) for e in self.entries]

    def retrieve(self, suite, source, feedback="", limit=5):
        suite = suite.removesuffix("-no-lemma")
        query = words(source + "\n" + feedback)
        identifiers = set(re.findall(r"\b\w+\b", source + "\n" + feedback))
        if "%" in source:
            query.add("mod")
            if "<" in source:
                query.add("small")
        scored = []
        for entry, tokens in zip(self.entries, self.token_sets):
            if entry["suite"] != suite or entry["name"].startswith("axiom_"):
                continue
            receiver = re.search(r"\bfor\s+(\w+)", entry["scope"])
            if receiver and receiver[1] not in identifiers:
                if not (receiver[1] == "Seq" and ("Vec" in identifiers or "@" in source)):
                    continue
            overlap = query & tokens
            score = len(overlap) / max(1, len(tokens)) ** 0.5
            score += 2 * len(words(entry["name"]) & query)
            score += 3 * (entry["name"] in identifiers)
            score += 3 * ("proof fn" in entry["signature"])
            if overlap:
                scored.append((score, entry["module"], entry["name"], entry))
        scored.sort(key=lambda r: (-r[0], r[1], r[2], r[3]["scope"]))
        return [r[3] for r in scored[:limit]]
