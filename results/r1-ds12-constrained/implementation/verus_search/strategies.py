"""Four distinct bounded searches over guarded Verus source states."""

import heapq
import itertools
import math
import re

from .engine import InvalidModelOutput, SAFETY
from .schemas import hierarchy_schema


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


def order_helpers(value, limit, source):
    if not isinstance(value, dict) or set(value) != {"helpers", "integration"}:
        raise InvalidModelOutput("Expected helpers and integration")
    helpers = value["helpers"]
    if (not isinstance(helpers, list) or not 1 <= len(helpers) <= limit
            or not isinstance(value["integration"], str) or not value["integration"].strip()):
        raise InvalidModelOutput("Empty/oversized helper plan")
    by_name = {}
    for helper in helpers:
        if (not isinstance(helper, dict) or set(helper) != {"name", "depends_on", "statement"}
                or not isinstance(helper["name"], str)
                or not re.fullmatch(r"godel_subgoal_\d+", helper["name"])
                or helper["name"] in by_name
                or re.search(r"\b" + helper["name"] + r"\b", source)
                or not isinstance(helper["depends_on"], list)
                or not all(isinstance(d, str) for d in helper["depends_on"])
                or len(helper["depends_on"]) != len(set(helper["depends_on"]))
                or not isinstance(helper["statement"], str) or not helper["statement"].strip()):
            raise InvalidModelOutput("Invalid helper name, dependency list, or statement")
        by_name[helper["name"]] = helper
    if any(d not in by_name for h in helpers for d in h["depends_on"]):
        raise InvalidModelOutput("Unknown helper dependency")
    ordered, completed = [], set()
    while len(ordered) < len(helpers):
        ready = [h for h in helpers if h["name"] not in completed
                 and set(h["depends_on"]) <= completed]
        if not ready:
            raise InvalidModelOutput("Cyclic helper dependencies")
        ordered.extend(ready)
        completed.update(h["name"] for h in ready)
    return ordered


def hierarchical(session, root):
    try:
        plan = session.ask("planner", SAFETY + session.context(root) + f"""
Extract 1-{session.limits.branches} useful helper lemmas to prove independently,
then integrate them. New helpers must be root-level proof functions inside verus!.
Return exactly {{"helpers":[{{"name":"godel_subgoal_0","depends_on":[],
"statement":"precise typed parameters, requires/ensures and purpose"}}],
"integration":"how to use the verified helpers in the original proof"}}.
Dependencies must form a DAG. No assumptions or unproved subgoals.""",
                           schema=hierarchy_schema(session.limits.branches))
        helpers = order_helpers(plan, session.limits.branches, root.source)
    except InvalidModelOutput as error:
        session.event({"kind": "invalid_hierarchy", "error": str(error)})
        return
    base = root
    for helper in helpers:
        session.iteration("helper", helper=helper["name"], depends_on=helper["depends_on"])
        extension_base = session.directory / "extension-base.rs"
        extension_base.write_text(base.source)
        state = base
        instruction = (
            f"Add and completely prove exactly one new root-level proof fn {helper['name']}. "
            f"Statement: {helper['statement']}\n"
            f"Use only established helpers {helper['depends_on']}. "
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
    for _ in range(session.limits.repairs + 1):
        base = session.propose(base, "Use the verified helpers to prove the ORIGINAL goals. "
                               "Keep all godel_subgoal_ function signatures and bodies unchanged. "
                               + plan["integration"])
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


METHODS = {
    "bestfs": bestfs, "mcts": mcts, "best-of-n": best_of_n,
    "hierarchical": hierarchical, "typed-library": typed_library,
}
