"""Locate the proof target in a task file and slice the context shown to a model."""

import re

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
    """Keep the target plus declarations it depends on, 2 hops, in source order."""
    body = verus_body(source)
    if body is None or len(source) <= max_chars:
        return source
    start, end = body
    spans = items(source, start, end)
    target = function_span(source, name)
    texts = [source[a:b] for a, b in spans]
    owners = [defined(t) for t in texts]
    anchor = next((k for k, (a, b) in enumerate(spans) if a <= target[0] < b), None)
    if anchor is None:
        return source[:max_chars]
    rank = {anchor: 0}
    needed = identifiers(texts[anchor]) - KEYWORDS
    for hop in (1, 2):
        added = set()
        for k, owned in enumerate(owners):
            if k not in rank and owned & needed:
                rank[k] = hop
                added |= identifiers(texts[k]) - KEYWORDS
        needed |= added
    kept, budget = set(), max_chars - (start + (len(source) - end))
    for k in sorted(rank, key=lambda k: (rank[k], -k)):
        if len(texts[k]) <= budget or k == anchor:
            kept.add(k)
            budget -= len(texts[k])
    if anchor in kept and len(texts[anchor]) > max_chars:
        return source[:start] + "\n// ... (context omitted) ...\n" + texts[anchor][-max_chars:] \
            + source[end:]
    parts, previous = [], -1
    for k in sorted(kept):
        parts.append(("\n// ... (omitted) ...\n" if k != previous + 1 else "") + texts[k])
        previous = k
    return source[:start] + "".join(parts) + source[end:]
