"""Bounded search policies and baselines over guarded Verus source states."""

from dataclasses import replace
import heapq
import itertools
import math
import re

from .engine import InvalidModelOutput, SAFETY, diagnostic_excerpt, repair_instruction
from .feedback import fingerprint


def direct(session, root):
    """One coder attempt: no planner, repair, retrieval override, or hidden pre-solve."""
    session.iteration("direct")
    session.propose(root, "Complete the TARGET proof using the supplied definitions and contracts.",
                    whole=True)


APPROACHES = (
    "Try a short direct proof: use the supplied definitions and exact available lemma contracts. "
    "Avoid unnecessary helpers and broad unfolding.",
    "Use explicit quantified reasoning: unfold only the relevant definitions, introduce arbitrary "
    "values, instantiate premises at the needed terms, and establish witnesses before choosing.",
    "Use a structural argument where justified: case-split on the relevant datatype or empty/nonempty "
    "collection, then use induction only if a valid decreasing recursive call is permitted by the "
    "unchanged contract. Otherwise use pointwise/extensional reasoning.",
    "Use small intermediate proof facts to bridge the preconditions to the postcondition. "
    "For state transitions cover each case and preserve frame/domain facts; for collection "
    "equalities prove both membership directions or pointwise equality.",
)


def restart_repair(session, root):
    """Planner-free diverse restarts; each has a bounded diagnostic-specific repair chain."""
    failures = []
    for index in range(session.limits.branches):
        session.iteration("restart", approach=index % len(APPROACHES))
        adaptive = session.features.get("adaptive_restarts", False)
        instruction = ("Complete the TARGET proof using the supplied definitions and contracts."
                       if adaptive and index == 0 else APPROACHES[index % len(APPROACHES)])
        if failures:
            instruction += "\nPrevious attempts failed; avoid repeating these diagnostics:\n" + "\n".join(
                failures[-2:])
        state = session.propose(root, instruction, whole=True)
        for _ in range(session.limits.repairs):
            if session.solved:
                break
            pattern = fingerprint(state.status, state.feedback)
            repeated = session.diagnostic_history[pattern] > 1
            if adaptive and (state.status == "duplicate" or repeated):
                session.event({"kind": "restart_decision", "reason": "repeated_diagnostic",
                               "pattern": pattern, "action": "fresh_approach"})
                break
            if not state.expandable:
                break
            session.phase = "repair"
            state = session.propose(state, repair_instruction(state), whole=True)
        if session.solved:
            return
        failures.append(state.status + ": " + diagnostic_excerpt(state.feedback, 1200))
        if adaptive:
            session.event({"kind": "restart_decision", "reason": state.status,
                           "pattern": fingerprint(state.status, state.feedback),
                           "action": "fresh_approach"})


def bestfs(session, root):
    queue, sequence = [], itertools.count()
    heapq.heappush(queue, (0, next(sequence), root))
    while queue and not session.solved:
        _, _, node = heapq.heappop(queue)
        if not node.expandable or node.depth >= session.limits.depth:
            continue
        session.iteration("frontier", frontier_size=len(queue) + 1, depth=node.depth)
        for action in session.plan(node):
            child = session.propose(node, action["instruction"])
            child.prior = node.prior * action["prior"]
            node.children.append(child)
            if session.solved:
                return
            if child.expandable:
                priority = -child.prior + 0.05 * child.depth - 0.1 * child.quality
                heapq.heappush(queue, (priority, next(sequence), child))


def best_of_n(session, root):
    for action in session.plan(root, whole=True):
        session.iteration("restart", depth=0)
        state = session.propose(root, "Produce a complete proof using: " + action["instruction"],
                                whole=True)
        for _ in range(session.limits.repairs):
            if session.solved or not state.expandable:
                break
            session.phase = "repair"
            state = session.propose(state, "Repair this whole-file proof using the diagnostics.",
                                    whole=True)
        if session.solved:
            return


def uct(parent, child, exploration):
    if child.visits == 0:
        return math.inf
    return child.value / child.visits + exploration * math.sqrt(
        math.log(max(1, parent.visits)) / child.visits)


def available(node, depth):
    if not node.expandable or node.depth >= depth:
        return False
    return node.actions is None or bool(node.actions) or any(
        available(child, depth) for child in node.children)


def mcts(session, root):
    # A simulation may visit a state before tree expansion reaches it. Reuse its
    # checked result rather than pruning that future expansion as a dead end.
    session.reuse_cached = True
    while available(root, session.limits.depth) and not session.solved:
        session.check()
        session.iteration("tree")
        node = root
        while True:
            if node.actions is None:
                node.actions = session.plan(node)
            if node.actions:
                action = node.actions.pop(0)
                child = session.propose(node, action["instruction"])
                child.prior = action["prior"]
                node.children.append(child)
                node = child
                break
            children = [c for c in node.children if available(c, session.limits.depth)]
            if not children:
                break
            node = max(children, key=lambda c: uct(node, c, session.limits.exploration))
        # Simulation is separate from the retained tree. Every rollout still
        # consumes the same real model/verifier budgets as expansion.
        rollout = node
        for _ in range(session.limits.rollout_depth):
            if (session.solved or not rollout.expandable
                    or rollout.depth >= session.limits.depth):
                break
            session.phase = "rollout"
            actions = session.plan(rollout)
            if not actions:
                break
            rollout = session.propose(rollout, actions[0]["instruction"])
        reward = 1.0 if session.solved else rollout.quality
        session.phase = "backpropagation"
        session.event({"kind": "backpropagation", "reward": reward, "depth": node.depth})
        while node is not None:
            node.visits += 1
            node.value += reward
            node = node.parent


def parse_helpers(text, limit, source):
    helpers = []
    for match in re.finditer(r"(?m)^\W*(godel_subgoal_\d+)\W*[:|-]\s*(.+)$", text):
        name = match[1]
        if (name not in [h["name"] for h in helpers] and len(helpers) < limit
                and not re.search(r"\b" + name + r"\b", source)):
            helpers.append({"name": name, "statement": match[2].strip()[:700]})
    if not helpers:
        raise InvalidModelOutput("No helper lemmas found")
    integration = re.search(r"(?mi)^\W*integration\W*[:|-]\s*(.+)$", text)
    return helpers, integration[1].strip()[:700] if integration else "Use the helper lemmas."


HELPER_PLAN = """
Decompose the proof: name 1-{count} helper lemmas that, once proved, make the
TARGET easy. A helper is a root-level `proof fn` with typed parameters and requires/ensures
(outside any impl: no `self` or `Self`; declare the type parameters and bounds it needs);
it may only use earlier helpers. Answer with exactly these lines and nothing else:
godel_subgoal_0: precise typed statement (requires/ensures) and purpose
godel_subgoal_1: ...
INTEGRATION: how the target's proof should use the helpers"""

REPLAN = """
Helpers already proved and frozen in this file (call them; never restate or change them):
{proved}
Earlier attempts in this search, most recent last:
{notes}
Plan 1-{count} NEW helper lemmas, named after godel_subgoal_ numbers not used in the file, that
close the remaining gap. Answer with exactly these lines and nothing else:
godel_subgoal_N: precise typed statement (requires/ensures) and purpose
INTEGRATION: how the target's proof should use all the helpers"""


def helper_instruction(helper):
    return (f"Add and completely prove exactly one new root-level proof fn {helper['name']}. "
            f"Statement: {helper['statement']}\n"
            "Leave every existing function, including its body, unchanged. "
            "Do not add other functions or attributes. If repairing, repair only this new helper.")


def prove_helper(session, base, helper, retry_rejected):
    """Prove one helper against a frozen base. With `retry_rejected`, a rejected or
    unparseable reply is retried from the base with the rejection reason instead of
    ending the attempt; failed proofs are repaired as before."""
    extension_base = session.directory / "extension-base.rs"
    extension_base.write_text(base.source)
    fresh = replace(base, chunk=None)
    parent, instruction, state = fresh, helper_instruction(helper), None
    for _ in range(session.limits.repairs + 1):
        session.iteration("integration")
        state = session.propose(parent, instruction, helper=helper["name"],
                                extension_base=extension_base)
        if state.status == "helper_verified":
            return state
        parent = state
        if not state.expandable:
            if not retry_rejected:
                return state
            session.event({"kind": "helper_retry", "name": helper["name"], "status": state.status})
            instruction = (helper_instruction(helper) + "\nThe previous reply was rejected ("
                           + state.status + "): " + state.feedback[:600])
            parent = fresh  # retry from the frozen base; never return the base itself
    return state


FAILED_ATTEMPT = """
A direct whole-proof attempt failed. Its TARGET proof and the verifier's diagnostics
show where the argument is stuck; plan helpers that close exactly that gap.
Failed attempt:
```rust
{attempt}
```
Diagnostics:
{diagnostics}
"""


def hierarchical(session, root, attempt_note=""):
    """Plan helpers, prove and freeze each, then assemble the full file.

    With the `hierarchy_replan` feature, a failed helper or failed assembly does not end
    the search: proved helpers stay frozen and the planner is asked for new helpers,
    up to `branches` planning rounds while budget remains."""
    replan = session.features.get("hierarchy_replan", False)
    base, proved, notes = root, [], []
    for round_index in range(session.limits.branches if replan else 1):
        prompt = attempt_note + HELPER_PLAN.format(count=session.limits.branches)
        if round_index:
            prompt = REPLAN.format(count=session.limits.branches,
                                   proved="\n".join(proved) or "(none)",
                                   notes="\n".join(notes[-3:]))
            prompt = attempt_note + prompt
        try:
            text = session.ask("planner", SAFETY + "\n\n" + session.context(replace(base, chunk=None))
                               + prompt)
            helpers, integration = parse_helpers(text, session.limits.branches, base.source)
        except InvalidModelOutput as error:
            session.event({"kind": "invalid_hierarchy", "error": str(error), "round": round_index})
            notes.append(f"Plan rejected: {error}")
            continue
        session.event({"kind": "hierarchy_plan", "round": round_index,
                       "helpers": helpers, "integration": integration})
        failed = None
        for helper in helpers:
            session.iteration("helper", helper=helper["name"])
            state = prove_helper(session, base, helper, replan)
            if state.status != "helper_verified":
                session.event({"kind": "unproved_subgoal", "name": helper["name"],
                               "status": state.status})
                failed = (f"{helper['name']} ({helper['statement'][:200]}) could not be proved: "
                          f"{state.status}: {diagnostic_excerpt(state.feedback, 500)}")
                break
            base = state
            session.freeze_helpers(base)
            proved.append(f"{helper['name']}: {helper['statement'][:300]}")
            session.event({"kind": "proved_subgoal", "name": helper["name"]})
        if failed:
            notes.append(failed)
            continue
        attempt = replace(base, chunk=None)
        for _ in range(session.limits.repairs + 1):
            attempt = session.propose(attempt, "Use the verified helpers to prove the ORIGINAL goals. "
                                      "Keep all godel_subgoal_ function signatures and bodies unchanged. "
                                      + integration)
            if session.solved or not attempt.expandable:
                break
        if session.solved:
            return
        notes.append(f"Assembly failed ({attempt.status}): "
                     + diagnostic_excerpt(attempt.feedback, 500))
        session.event({"kind": "assembly_failed", "status": attempt.status, "round": round_index})


def hierarchical_fallback(session, root):
    """Attempt first, decompose on failure (after Hilbert and DeepSeek-Prover-V2).

    Phase 1 is one whole-proof attempt with its bounded repair chain, identical to the
    first restart of restart-repair. Only if it fails does the planner decompose,
    seeing the failed attempt and its diagnostics; the rest is `hierarchical`."""
    session.iteration("attempt")
    state = session.propose(root, APPROACHES[0], whole=True)
    for _ in range(session.limits.repairs):
        if session.solved or not state.expandable:
            break
        session.phase = "repair"
        state = session.propose(state, repair_instruction(state), whole=True)
    if session.solved:
        session.event({"kind": "solved_phase", "solved_by": "attempt"})
        return
    note = ""
    if state.status in ("proof_failed", "compiler_failed", "syntax_failed", "timeout"):
        chunk = state.chunk or ""
        note = FAILED_ATTEMPT.format(attempt=chunk[-4000:],
                                     diagnostics=diagnostic_excerpt(state.feedback, 1500))
    session.event({"kind": "decompose", "after_status": state.status, "with_attempt": bool(note)})
    hierarchical(session, root, note)
    if session.solved:
        session.event({"kind": "solved_phase", "solved_by": "decomposition"})


def typed_library(session, root):
    from .library_search import candidates
    attempted = False
    for source, entry, call in candidates(root.source, session.task["suite"], session.library):
        attempted = True
        session.iteration("library")
        session.event({"kind": "library_application", "entry": entry, "call": call})
        session.evaluate(source, root)
        if session.solved:
            return
    if not attempted:
        session.event({"kind": "unsupported_library_surface"})


def template_search(session, root):
    """Model-free enumeration of vstd broadcast-hint templates; a separate arm, never a pre-solve."""
    from .templates import candidates
    attempted = False
    # Leave verifier budget for the original-input check.
    for source, hints in candidates(root.source, session.target, session.limits.verifier_calls - 2):
        attempted = True
        session.iteration("template")
        session.event({"kind": "template_application", "hints": list(hints)})
        session.evaluate(source, root)
        if session.solved:
            return
    if not attempted:
        session.event({"kind": "unsupported_template_surface"})


MODEL_FREE = {"typed-library", "template-search"}

METHODS = {
    "bestfs": bestfs, "mcts": mcts, "best-of-n": best_of_n,
    "hierarchical": hierarchical, "hierarchical-fallback": hierarchical_fallback,
    "typed-library": typed_library,
    "direct": direct, "restart-repair": restart_repair, "template-search": template_search,
}
