"""Small deterministic diagnostic rules; no learned controller or error-count reward."""

import re


RULES = (
    ("outer_generic", r"can't use generic parameters from outer item",
     "Nested helper functions cannot capture outer generics or values. Give each helper its own "
     "explicit generic parameters, bounds, and value arguments, or inline the proof. "
     "If this error points inside `reveal(spec_fn::<T>)`, use `reveal(spec_fn)` without the "
     "outer generic turbofish: the reveal macro introduces an inner item. "
     "Do not change the original target signature."),
    ("invalid_trigger", r"triggers cannot contain|trigger.*(?:does not cover|must cover|must mention)",
     "A trigger must be an application or field/index expression, not a quantifier, lambda, "
     "choose, or implication. Each trigger group must cover every quantified variable. "
     "Mark a suitable term such as `#[trigger] s.contains(x)`, not the whole formula."),
    ("missing_trigger", r"Could not automatically infer triggers",
     "Add an explicit trigger to an existing application containing the bound variables. "
     "For `assert forall`, prefer `assert forall|x: T| P(x) implies Q(x) by { ... };` "
     "and instantiate quantified premises inside the block. Do not invent a trigger function."),
    ("type_mismatch", r"mismatched types|arguments to this function are incorrect",
     "Read the expected/found types and callee declaration in the diagnostics. In spec arithmetic "
     "`int`, `nat`, and machine integers differ; annotate witnesses/intermediates and use explicit "
     "casts only where justified by bounds. A proof with a return value needs a tail expression "
     "of the exact declared type, not a final assertion or a semicolon. Preserve the contract."),
    ("proof_reveal", r"reveal/fuel statements require a spec-mode function",
     "Do not reveal a proof function. Call it with its required arguments and use its ensures "
     "clause; reveal is for spec definitions, not proof lemmas."),
    ("return_value", r"implicitly returns.*\(\)|expected.*found.*\(\)",
     "Return the declared witness/value as the final expression without a semicolon. "
     "Prove the postcondition for that same value; do not merely assert it for another witness."),
    ("missing_name", r"cannot find (?:function|value|type)|not found in",
     "Remove the unresolved name; do not guess another lemma. Use exact supplied declarations "
     "and indexed module paths, or prove the needed intermediate fact directly."),
)


def categories(text):
    return [name for name, pattern, _ in RULES if re.search(pattern, text, re.I | re.S)]


def focused_feedback(text):
    selected = set(categories(text))
    return "\n".join(message for name, _, message in RULES if name in selected)


def fingerprint(status, text):
    """Ignore file locations and verbose notes, retaining diagnostic kind/message."""
    messages = re.findall(r"(?m)^error(?:\[[^]]+\])?: ([^\n]+)", text)
    if messages:
        return status + ":" + "|".join(sorted(set(messages)))
    return status + ":" + ",".join(categories(text))


def solver_guidance(source, feedback=""):
    hints = []
    if re.search(r"\*|(?:nonlinear|non-linear)", source + feedback):
        hints.append(
            "For polynomial integer equalities/inequalities, use a small "
            "`assert(P) by (nonlinear_arith);` with the needed premises explicitly available. "
            "The default linear solver need not distribute symbolic multiplication.")
    if "=~=" in source or re.search(r"\b(?:Seq|Set|Map)\b", source):
        hints.append(
            "Establish sequence lengths/index bounds or set/map domain membership before "
            "extensional equality. Use `assert forall|i: int| 0 <= i < s.len() implies "
            "s[i] == t[i] by { ... };` for pointwise sequence equality. "
            "For sets prove `s.contains(x) <==> t.contains(x)` under a quantified assertion.")
    return "\n".join(hints)
