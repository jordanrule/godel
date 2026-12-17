"""Locate the proof target in a task file and slice the context shown to a model."""

import re

from .inference import ContextLimit
from .core import command

QUALIFIERS = ("pub", "proof", "spec", "exec", "open", "closed", "unsafe", "const", "broadcast",
              "tracked", "ghost", "async", "extern", "fn")
CONTINUATION = set(",{&|=).+-*/<>?:.")


def target_name(task_id):
    return task_id.rsplit("__", 1)[-1]


def find_target(task_id, source):
    """Task-name suffix when it names a function, else the last function with an empty body."""
    name = target_name(task_id)
    if function_span(source, name):
        return name
    empty = [m[1] for m in re.finditer(r"\bfn\s+(\w+)[^{;]*\{\s*\}", source)]
    if empty:
        return empty[-1]
    raise ValueError(f"No proof target for {task_id}")


def skip_atom(text, i):
    """Return the index after a comment/string/char literal starting at i, else i."""
    if text.startswith("//", i):
        end = text.find("\n", i)
        return len(text) if end < 0 else end
    if text.startswith("/*", i):
        end = text.find("*/", i + 2)
        return len(text) if end < 0 else end + 2
    if text[i] == '"':
        j = i + 1
        while j < len(text) and text[j] != '"':
            j += 2 if text[j] == "\\" else 1
        return j + 1
    if text[i] == "'" and re.match(r"'(?:\\.[^']*|[^'\\])'", text[i:i + 8]):
        return i + re.match(r"'(?:\\.[^']*|[^'\\])'", text[i:i + 8]).end()
    return i


def matching(text, start):
    """Index of the brace closing the one at start, or -1."""
    depth, i = 0, start
    while i < len(text):
        skipped = skip_atom(text, i)
        if skipped != i:
            i = skipped
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def following(text, end):
    i = end
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text.startswith("//", i) or text.startswith("/*", i):
            i = skip_atom(text, i)
        else:
            return text[i]
    return ""


def function_span(source, name, start_at=0, with_open=False):
    """Span (start, end) of the last fn with this name that has a body, including attributes."""
    found = None
    for match in re.finditer(r"\bfn\s+" + re.escape(name) + r"\b", source):
        if match.start() < start_at:
            continue
        i, paren = match.end(), 0
        while i < len(source):
            skipped = skip_atom(source, i)
            if skipped != i:
                i = skipped
                continue
            c = source[i]
            if c in "([":
                paren += 1
            elif c in ")]":
                paren -= 1
            elif c == ";" and paren == 0:
                break
            elif c == "{" and paren == 0:
                close = matching(source, i)
                if close < 0:
                    break
                # `match x { .. }` inside ensures is followed by more signature text.
                if following(source, close + 1) not in CONTINUATION:
                    line = source.rfind("\n", 0, match.start()) + 1
                    while True:
                        prev = source.rfind("\n", 0, max(0, line - 1)) + 1
                        text = source[prev:line].strip()
                        if line > 0 and (text.startswith("#[") or text.startswith("///")):
                            line = prev
                        else:
                            break
                    found = (line, close + 1, i) if with_open else (line, close + 1)
                    break
                i = close
            i += 1
    return found


def target_chunk(source, name):
    span = function_span(source, name)
    if span is None:
        raise ValueError(f"No function body named {name}")
    return source[span[0]:span[1]]


def verus_body(source):
    match = re.search(r"verus!\s*\{", source)
    if not match:
        return None
    end = matching(source, match.end() - 1)
    return match.end(), (len(source) if end < 0 else end)


def items(source, start, end):
    """Split the verus! body into top-level items as (start, end) spans."""
    spans, i, begin, depth = [], start, start, 0
    while i < end:
        skipped = skip_atom(source, i)
        if skipped != i:
            i = skipped
            continue
        c = source[i]
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                spans.append((begin, i + 1))
                begin = i + 1
        elif c == ";" and depth == 0:
            spans.append((begin, i + 1))
            begin = i + 1
        i += 1
    return spans


def root_insertion(source, name):
    """Offset at which a new root-level helper can precede the target.

    A target nested in an `impl` (or other item) gets helpers appended at the end of
    the `verus!` body, so they stay root-level `proof fn`s; the additions guard rejects
    a new item placed before an existing impl. A root-level target keeps the helper
    directly before its own attributes."""
    span = function_span(source, name)
    if span is None:
        raise ValueError(f"No function body named {name}")
    body = verus_body(source)
    if body is None:
        return span[0]
    for begin, end in items(source, *body):
        if not begin <= span[0] < end:
            continue
        depth, i = 0, begin
        while i < span[0]:
            skipped = skip_atom(source, i)
            if skipped != i:
                i = skipped
                continue
            depth += {"{": 1, "}": -1}.get(source[i], 0)
            i += 1
        if depth == 0:
            return span[0]
        return body[1]
    return span[0]


def identifiers(text):
    return set(re.findall(r"[A-Za-z_]\w*", text))


KEYWORDS = {"pub", "fn", "proof", "spec", "open", "closed", "requires", "ensures", "let", "if",
            "else", "match", "self", "Self", "int", "nat", "bool", "true", "false", "forall",
            "exists", "impl", "for", "use", "mut", "ghost", "tracked", "exec", "decreases",
            "invariant", "while", "return", "struct", "enum", "type", "const", "trait", "where",
            "in", "as", "usize", "u64", "u8", "i64", "Seq", "Set", "Map", "vstd", "prelude"}


def defined(text):
    names = set(re.findall(r"\b(?:fn|struct|enum|type|trait|const|mod)\s+([A-Za-z_]\w*)", text))
    names |= set(re.findall(r"\bimpl\b[^{]*?\b([A-Z]\w*)", text[:400]))
    return names


def slice_context(source, name, max_chars):
    """Keep complete transitive dependencies, or fail explicitly rather than truncate them."""
    body = verus_body(source)
    if len(source) <= max_chars:
        return source
    if body is None:
        raise ContextLimit("Cannot safely slice this source; context character ceiling exceeded")
    start, end = body
    spans = items(source, start, end)
    target = function_span(source, name)
    texts = [source[a:b] for a, b in spans]
    owners = [defined(t) for t in texts]
    anchor = next((k for k, (a, b) in enumerate(spans)
                   if target and a <= target[0] < b), None)
    if anchor is None:
        raise ContextLimit("Cannot locate a complete target item for dependency context")
    kept = {anchor}
    kept.update(k for k, text in enumerate(texts) if not owners[k] or re.search(r"\buse\s", text))
    needed = identifiers(texts[anchor]) - KEYWORDS
    needed |= set().union(*(identifiers(texts[k]) - KEYWORDS for k in kept))
    while True:
        added = set()
        for k, owned in enumerate(owners):
            if k not in kept and owned & needed:
                kept.add(k)
                added |= identifiers(texts[k]) - KEYWORDS
        if not added - needed:
            break
        needed |= added
    parts, previous = [], -1
    for k in sorted(kept):
        parts.append(("\n// ... (omitted) ...\n" if k != previous + 1 else "") + texts[k])
        previous = k
    if previous < len(texts) - 1:
        parts.append("\n// ... (unrelated items omitted) ...\n")
    result = source[:start] + "".join(parts) + source[end:]
    if len(result) > max_chars:
        raise ContextLimit(
            f"Complete target/dependency context needs {len(result)} characters; "
            f"configured ceiling is {max_chars}; no required item was truncated")
    return result


def ast_context(path, name, max_chars, guard, timeout, chunk=None):
    """AST declaration graph; proof/exec dependencies expose contracts, never their bodies."""
    result = command([guard, "context", str(path), name], timeout)
    if result["returncode"] != 0:
        raise ContextLimit("AST context extraction failed: " + result["stderr"])
    nodes = []
    for line in result["stdout"].splitlines():
        key, separator, text = line.partition("\t")
        if not separator:
            raise ValueError("Malformed AST context record")
        nodes.append((key, text))
    targets = [i for i, (_, text) in enumerate(nodes)
               if re.search(r"\bfn\s+" + re.escape(name) + r"\b", text)]
    if len(targets) > 1 and chunk is not None:
        # Same-named methods in several impls: the target is the node holding the exact chunk.
        squeezed = re.sub(r"\s+", "", chunk)
        exact = [i for i in targets if squeezed in re.sub(r"\s+", "", nodes[i][1])]
        targets = (exact or targets)[-1:]
    if len(targets) != 1:
        raise ContextLimit(f"AST context needs one unambiguous target; found {len(targets)}")
    # Keep imports/macros/unknown declarations conservatively; named items follow references.
    kept = set(targets) | {i for i, (key, _) in enumerate(nodes) if not key}
    needed = set().union(*(identifiers(nodes[i][1]) for i in kept)) - {name}
    while True:
        added = {i for i, (key, _) in enumerate(nodes) if key in needed} - kept
        if not added:
            break
        kept |= added
        needed |= set().union(*(identifiers(nodes[i][1]) for i in added))
    text = ("// PROMPT ONLY: dependency proof/exec bodies replaced with empty stubs.\n"
            "// Only their contracts are available; stubs are NOT verified proofs.\n"
            "// Unreferenced named declarations omitted; original file is always verified.\n"
            + "\n".join(nodes[i][1] for i in sorted(kept)))
    if len(text) > max_chars:
        raise ContextLimit(f"AST target/dependency context needs {len(text)} characters; "
                           f"configured ceiling is {max_chars}; no required item was truncated")
    return text
