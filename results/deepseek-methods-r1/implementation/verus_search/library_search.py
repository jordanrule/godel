"""Bounded, model-free library lemma application; no benchmark answers are read."""

import re


def split_types(text):
    parts, start, depth = [], 0, 0
    for index, char in enumerate(text):
        if char in "(<[":
            depth += 1
        elif char in ")]" or (char == ">" and (not index or text[index - 1] != "-")):
            depth -= 1
        elif char == "," and depth == 0:
            parts.append(text[start:index].strip())
            start = index + 1
    if text[start:].strip():
        parts.append(text[start:].strip())
    return parts


def parameters(signature):
    match = re.search(r"\bfn\s+\w+(?:\s*<[^()]*>)?\s*\(", signature)
    if not match:
        return None
    start, depth = match.end(), 1
    end = start
    for end in range(start, len(signature)):
        depth += (signature[end] == "(") - (signature[end] == ")")
        if depth == 0:
            break
    if depth:
        return None
    result = []
    for item in split_types(signature[start:end]):
        if item == "self":
            result.append(("self", None))
            continue
        variable = re.fullmatch(r"(\w+)\s*:\s*(.+)", item, re.S)
        if not variable:
            return None
        result.append((variable[1], re.sub(r"\s+", "", variable[2])))
    return result


def unify(expected, actual, bindings):
    expected = re.sub(r"\s+", "", expected)
    actual = re.sub(r"\s+", "", actual)
    bindings = dict(bindings)
    if re.fullmatch(r"[A-Z]", expected):
        if expected in bindings and bindings[expected] != actual:
            return None
        bindings[expected] = actual
        return bindings
    a = re.fullmatch(r"(\w+)<(.*)>", expected)
    b = re.fullmatch(r"(\w+)<(.*)>", actual)
    if a and b and a[1] == b[1]:
        left, right = split_types(a[2]), split_types(b[2])
        if len(left) != len(right):
            return None
        for x, y in zip(left, right):
            bindings = unify(x, y, bindings)
            if bindings is None:
                return None
        return bindings
    substituted = re.sub(r"\b[A-Z]\b", lambda m: bindings.get(m[0], m[0]), expected)
    return bindings if substituted == actual else None


def candidates(source, suite, library):
    targets = list(re.finditer(
        r"\bproof\s+fn\s+\w+(?P<header>[^{}]*?)(?P<body>\{\s*\})", source, re.S,
    ))
    if len(targets) != 1:
        return
    target = targets[0]
    header = source[target.start():target.start("body")]
    pool = parameters(header)
    if pool is None:
        return
    goal_match = re.search(r"\bensures\s+(.*)", header, re.S)
    if not goal_match:
        return
    goal = goal_match[1].strip().rstrip(",").strip()
    universal = re.fullmatch(r"forall\s*\|([^|]+)\|\s*(.*)", goal, re.S)
    if universal:
        extra = parameters("fn quantified(" + universal[1] + ")")
        if extra is None:
            return
        pool += extra
    terms = [(name, typ) for name, typ in pool if typ is not None]
    for literal in re.finditer(r"\bseq!\[([^\]]+)\]", goal):
        names = [n.strip() for n in literal[1].split(",")]
        types = {typ for name, typ in terms if name in names}
        if len(types) == 1 and all(any(name == n for name, _ in terms) for n in names):
            terms.append((literal[0], f"Seq<{next(iter(types))}>"))
    terms += [(f"({name} as nat)", "nat") for name, typ in list(terms) if typ == "int"]
    for entry in library.retrieve(suite, source, limit=80):
        if "proof fn" not in entry["signature"]:
            continue
        params = parameters(entry["signature"])
        if params is None:
            continue
        receiver = re.search(r"\bfor\s+(.+)$", entry["scope"])
        if receiver:
            params = [("self", receiver[1]) if name == "self" else (name, typ)
                      for name, typ in params]
        elif any(typ is None for _, typ in params):
            continue
        states = [([], {})]
        for _, expected in params:
            next_states = []
            for args, substitutions in states:
                for name, actual in terms:
                    bound = unify(expected, actual, substitutions)
                    if bound is not None:
                        next_states.append((args + [name], bound))
            states = next_states[:16]
        for args, _ in states[:4]:
            if receiver:
                if not args:
                    continue
                call = f"{args[0]}.{entry['name']}({', '.join(args[1:])});"
            else:
                call = f"{entry['module']}::{entry['name']}({', '.join(args)});"
            if universal:
                condition = universal[2].split("==>", 1)[0].strip() if "==>" in universal[2] else None
                step = f"if {condition} {{ {call} }}" if condition else call
                body = f"{{\n    assert forall|{universal[1]}| {universal[2]} by {{\n        {step}\n    }};\n}}"
            else:
                body = "{\n    " + call + "\n}"
            yield source[:target.start("body")] + body + source[target.end("body"):], entry, call
