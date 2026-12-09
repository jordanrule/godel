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


def hierarchical(session, root):
    try:
        text = session.ask("planner", SAFETY + "\n\n" + session.context(root) + f"""
Decompose the proof: name 1-{session.limits.branches} helper lemmas that, once proved, make the
TARGET easy. A helper is a root-level `proof fn` with typed parameters and requires/ensures;
it may only use earlier helpers. Answer with exactly these lines and nothing else:
godel_subgoal_0: precise typed statement (requires/ensures) and purpose
godel_subgoal_1: ...
INTEGRATION: how the target's proof should use the helpers""")
        helpers, integration = parse_helpers(text, session.limits.branches, root.source)
    except InvalidModelOutput as error:
        session.event({"kind": "invalid_hierarchy", "error": str(error)})
        return
    base = root
    for helper in helpers:
        session.iteration("helper", helper=helper["name"])
        extension_base = session.directory / "extension-base.rs"
        extension_base.write_text(base.source)
        state = replace(base, chunk=None)
        instruction = (
            f"Add and completely prove exactly one new root-level proof fn {helper['name']}. "
            f"Statement: {helper['statement']}\n"
            "Leave every existing function, including its body, unchanged. "
            "Do not add other functions. If repairing, repair only this new helper."
        )
        for _ in range(session.limits.repairs + 1):
            session.iteration("integration")
            state = session.propose(state, instruction, helper=helper["name"],
                                    extension_base=extension_base)
            if state.status == "helper_verified" or not state.expandable:
                break
        if state.status != "helper_verified":
            session.event({"kind": "unproved_subgoal", "name": helper["name"],
                           "status": state.status})
            return
        base = state
        session.freeze_helpers(base)
        session.event({"kind": "proved_subgoal", "name": helper["name"]})
    base = replace(base, chunk=None)
    for _ in range(session.limits.repairs + 1):
        base = session.propose(base, "Use the verified helpers to prove the ORIGINAL goals. "
                               "Keep all godel_subgoal_ function signatures and bodies unchanged. "
                               + integration)
        if session.solved or not base.expandable:
            return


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
    "hierarchical": hierarchical, "typed-library": typed_library,
    "direct": direct, "restart-repair": restart_repair, "template-search": template_search,
}
