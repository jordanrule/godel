"""Static Verus guidance plus retrieval of verified proof examples (never benchmark answers)."""

import math
from pathlib import Path
import re

from .focus import function_span
from .library import words

CHEATSHEET = """Verus proof cheat sheet (Rust syntax; proof code is ghost code):
- Proof fn bodies are statements: `assert(P);`, `assert(P) by { ... }`,
  `assert forall|x: T| P(x) implies Q(x) by { ... }`, `assert forall|x: T| Q(x) by { ... }`,
  `assert(a =~= b);` for Seq/Set/Map extensional equality, then call lemmas with explicit arguments.
- Prove facts about recursive spec fns by induction: recurse on a smaller argument and give
  `decreases` (for example `decreases s.len()`); guard the recursive call with a branch.
- Instantiate hypotheses by mentioning the trigger term: `assert(f(k) > k);` uses `forall|i| #[trigger] f(i) > i`.
- Unfold definitions with `reveal(name);` or by asserting the definition's body; closed spec fns need `reveal`.
- Exists: provide a witness with `assert(P(w));` or use `choose|x: T| P(x)`.
- Spec values: `Seq`/`Set`/`Map` (`s.len()`, `s[i]`, `s.push(x)`, `s.drop_last()`, `s.last()`, `s.contains(x)`,
  `s.insert(x)`, `s.remove(x)`, `s.finite()`, `m.dom()`, `m[k]`); integers are `int`/`nat`; no `Option` methods on
  generics; closures are `|x: T| expr`; `==>` implication, `<==>`, `&&&`/`|||` bullets.
- Do NOT write `var`, `for x in set`, mutable collections, `unwrap`, `println!`, `assume`, `admit`, or `#[verifier::external_body]`.
- Exec loops need `invariant` (all facts used afterwards, including bounds such as `i <= len`) and `decreases len - i`.
  `Vec` contents are reasoned about through `v@` (a Seq).
- Proof functions may return values (`-> (r: T)`); compute them in the body with ghost code and recursion.
- Only change function bodies/invariants, or add new helper `proof fn`s with complete proofs. Never change signatures or specs."""


def systems_guidance(target):
    hints = [
        "Systems-proof guidance: supplied spec definitions and lemma contracts are authoritative. "
        "Do not invent library functions or import paths. Library contracts are not automatic "
        "facts: a proof-function call requires proving its preconditions."
    ]
    if re.search(r"\b(?:forall|exists|TempPred|entails|leads_to|satisfied_by)\b", target):
        hints.append(
            "For quantified/temporal goals, distinguish validity on every execution from truth "
            "on one execution. Unfold the relevant definitions, introduce the universally "
            "quantified execution/index/value, and explicitly instantiate premises at that term. "
            "Use `assert forall|x: T| P(x) implies Q(x) by { ... };` for pointwise reasoning. "
            "Use `#[trigger]` on a suitable application containing every bound variable. "
            "Prove existence before `choose`; annotate numeric witnesses as `int` or `nat`."
        )
    if re.search(r"\b(?:Seq|Set|Map|filter|dom|contains)\b|=~=", target):
        hints.append(
            "For collection equality, establish pointwise equality or membership equivalence "
            "with explicit bounds/domain facts before asserting extensional equality (`=~=`). "
            "Unfold filter/membership definitions only as needed; use an existing lemma only "
            "if its exact declaration is present."
        )
    if re.search(r"\b(?:while|invariant|next|transition)\b", target):
        hints.append(
            "For loop/transition invariants, prove initialization, preservation for each actual "
            "case, and the implication to the postcondition. Keep bounds, domains, and frame "
            "facts available; do not alter executable transitions or invariant definitions."
        )
    return "\n".join(hints)


def contract(text):
    match = re.search(r"\bensures\b(.*?)(?:\n\s*(?:decreases|{)|\{)", text, re.S)
    return re.sub(r"\s+", "", match[1]) if match else ""


def idioms(path):
    sections = re.split(r"(?m)^// IDIOM ", Path(path).read_text())[1:]
    out = []
    for number, section in enumerate(sections):
        title, _, code = section.partition("\n")
        code = code.rstrip()
        if number == len(sections) - 1:
            code = code[:-1].rstrip()  # verus! closing brace
        out.append({"source": "idiom:" + title.split(":")[0], "text": f"// {title}\n{code}\n"})
    return out


def vstd_proofs(files):
    out = []
    for path in files:
        source = Path(path).read_text()
        for match in re.finditer(r"\bproof\s+fn\s+(\w+)", source):
            span = function_span(source, match[1], match.start() - 1)
            if not span or span[0] > match.start():
                continue
            text = source[span[0]:span[1]]
            body = text[text.rfind("{"):]
            if match[1].startswith("axiom_") or len(body.strip()) < 30 or len(text) > 1800:
                continue
            out.append({"source": f"vstd:{Path(path).name}:{match[1]}", "text": text + "\n"})
    return out


class Examples:
    """Lexical TF-IDF over verified proofs: vstd bodies and hand-checked idioms."""

    def __init__(self, entries):
        self.entries = entries
        self.tokens = [words(e["text"]) for e in entries]
        frequency = {}
        for tokens in self.tokens:
            for token in tokens:
                frequency[token] = frequency.get(token, 0) + 1
        self.idf = {t: math.log(1 + len(entries) / n) for t, n in frequency.items()}

    def retrieve(self, query, target="", limit=3, idiom_limit=2):
        """Exclude the target's own name and ensures clause: vstd contains some benchmark lemmas."""
        q = words(query)
        name = re.search(r"\bfn\s+(\w+)", target)
        goal = contract(target)
        scored = []
        for entry, tokens in zip(self.entries, self.tokens):
            entry_name = re.search(r"\bfn\s+(\w+)", entry["text"])
            if name and entry_name and entry_name[1] == name[1]:
                continue
            if goal and contract(entry["text"]) == goal:
                continue
            score = sum(self.idf[t] for t in q & tokens) / (len(tokens) ** 0.5 + 1)
            scored.append((score, entry["source"], entry))
        scored.sort(key=lambda r: (-r[0], r[1]))
        picked = []
        for kind, cap in (("idiom", idiom_limit), ("vstd", limit)):
            picked += [r[2] for r in scored if r[1].startswith(kind) and r[0] > 0][:cap]
        return picked
