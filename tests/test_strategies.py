import json
import math
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verus_search.core import apply_edits, final_json
from verus_search.engine import Exhausted, InvalidModelOutput, Limits, Session, State
from verus_search.inference import ContextLimit, InferenceError
from verus_search.strategies import bestfs, best_of_n, hierarchical, mcts, order_helpers, uct


class GraphSession:
    """Finite search graph whose ordering distinguishes tree policies."""
    def __init__(self, graph, actions, **limits):
        self.graph, self.actions = graph, actions
        self.limits = Limits(**limits)
        self.planned, self.proposed, self.solved = [], [], None
        self.reuse_cached = False
        self.steps = 0
        self.iterations = 0
        self.phase = "preflight"
        self.events = []

    def iteration(self, phase, **details):
        self.iterations += 1
        self.phase = phase
        self.event({"kind": "iteration", **details})

    def event(self, value):
        self.events.append(value)

    def check(self):
        self.steps += 1
        if self.steps > 100:
            raise AssertionError("Search did not terminate")

    def plan(self, node, whole=False):
        self.check()
        self.planned.append(node.source)
        return [dict(a) for a in self.actions.get(node.source, [])]

    def propose(self, parent, instruction, whole=False, **kwargs):
        self.check()
        self.proposed.append((parent.source, instruction, whole))
        target, status = self.graph[(parent.source, instruction)]
        node = State(target, status, "", parent.depth + 1, parent=parent)
        if status == "verified":
            self.solved = node
        return node


def action(name, prior=1):
    return {"instruction": name, "prior": prior}


class TraversalTests(unittest.TestCase):
    def test_bestfs_prefers_global_frontier_over_last_child(self):
        session = GraphSession(
            {("root", "A"): ("a", "proof_failed"), ("root", "B"): ("b", "proof_failed"),
             ("a", "C"): ("c", "compiler_failed"), ("b", "win"): ("proof", "verified")},
            {"root": [action("A", .6), action("B", .4)], "a": [action("C", .1)],
             "b": [action("win")], "c": [action("unused")]},
        )
        root = State("root", "proof_failed", "")
        bestfs(session, root)
        self.assertEqual(session.planned, ["root", "a", "b"])
        self.assertIsNotNone(session.solved)

    def test_bestfs_depth_and_unsafe_states_are_not_expanded(self):
        session = GraphSession(
            {("root", "A"): ("a", "unsafe_edit"), ("root", "B"): ("b", "proof_failed")},
            {"root": [action("A"), action("B")]}, depth=1,
        )
        bestfs(session, State("root", "proof_failed", ""))
        self.assertEqual(session.planned, ["root"])

    def test_best_of_n_restarts_each_trajectory_and_repairs_whole_files(self):
        session = GraphSession(
            {("root", "Produce a complete proof using: A"): ("a", "proof_failed"),
             ("a", "Repair this whole-file proof using the diagnostics."): ("bad", "compiler_failed"),
             ("root", "Produce a complete proof using: B"): ("b", "proof_failed"),
             ("b", "Repair this whole-file proof using the diagnostics."): ("win", "verified")},
            {"root": [action("A"), action("B")]}, repairs=1,
        )
        best_of_n(session, State("root", "proof_failed", ""))
        self.assertEqual([p[0] for p in session.proposed], ["root", "a", "root", "b"])
        self.assertTrue(all(p[2] for p in session.proposed))
        self.assertIsNotNone(session.solved)

    def test_mcts_explores_branches_and_backpropagates_terminal_reward(self):
        session = GraphSession(
            {("root", "A"): ("a", "proof_failed"), ("root", "B"): ("b", "proof_failed"),
             ("a", "dead"): ("dead", "compiler_failed"),
             ("b", "win"): ("proof", "verified")},
            {"root": [action("A", .9), action("B", .1)],
             "a": [action("dead")], "b": [action("win")]}, rollout_depth=0, depth=2,
        )
        root = State("root", "proof_failed", "")
        mcts(session, root)
        self.assertEqual([p[:2] for p in session.proposed],
                         [("root", "A"), ("root", "B"), ("a", "dead"), ("b", "win")])
        self.assertEqual(root.visits, 4)
        self.assertAlmostEqual(root.value, .2 + .2 + .05 + 1)
        self.assertEqual(root.children[1].visits, 2)
        self.assertAlmostEqual(root.children[1].value, 1.2)

    def test_mcts_rollout_consumes_steps_without_becoming_tree_children(self):
        session = GraphSession(
            {("root", "A"): ("a", "proof_failed"), ("a", "win"): ("proof", "verified")},
            {"root": [action("A")], "a": [action("win")]}, rollout_depth=1,
        )
        root = State("root", "proof_failed", "")
        mcts(session, root)
        self.assertEqual(len(root.children), 1)
        self.assertEqual(root.children[0].children, [])
        self.assertEqual(root.visits, 1)
        self.assertEqual(root.value, 1)

    def test_uct_exploration_and_unvisited(self):
        root = State("", "proof_failed", "", visits=100)
        high = State("", "proof_failed", "", visits=90, value=45)
        low = State("", "proof_failed", "", visits=1, value=0)
        self.assertGreater(uct(root, low, 1.4), uct(root, high, 1.4))
        self.assertEqual(uct(root, State("", "proof_failed", ""), 1), math.inf)

    def test_hierarchy_topologically_sorts_and_rejects_cycles(self):
        h0 = {"name": "godel_subgoal_0", "depends_on": [], "statement": "ensures true"}
        h1 = {"name": "godel_subgoal_1", "depends_on": ["godel_subgoal_0"], "statement": "ensures true"}
        self.assertEqual(order_helpers({"helpers": [h1, h0], "integration": "use both"}, 3, ""),
                         [h0, h1])
        for bad in (
            [dict(h0, depends_on=["godel_subgoal_1"]), h1],
            [dict(h0, depends_on=["missing"])], [h0, h0],
        ):
            with self.assertRaises(InvalidModelOutput):
                order_helpers({"helpers": bad, "integration": "use"}, 3, "")


class FakeLibrary:
    def retrieve(self, *args, **kwargs):
        return []


class QueueModel:
    def __init__(self, values):
        self.values = iter(values)
        self.calls = []

    def generate(self, prompt, max_tokens, seed, timeout, temperature, schema=None):
        self.calls.append((prompt, max_tokens, seed, timeout))
        value = next(self.values)
        if isinstance(value, Exception):
            raise value
        return {"content": json.dumps(value), "usage": {"prompt_tokens": 13, "completion_tokens": 7},
                "finish_reason": "stop"}


class SessionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.config = {"guard": "guard", "verify_timeout": 10, "request_timeout": 10,
                       "verifiers": {"VeruSAGE-Bench": {"binary": "verus", "args": []}}}
        self.task = {"input": "ROOT", "id": "test", "suite": "VeruSAGE-Bench", "family": "Anvil"}
        self.planner, self.coder = QueueModel([]), QueueModel([])

    def session(self, **limits):
        return Session(self.config, self.task, {"planner": self.planner, "coder": self.coder},
                       FakeLibrary(), Path(self.tmp.name) / "attempt", Limits(**limits), 42)

    def test_role_routing_and_exact_token_budget(self):
        self.planner = QueueModel([{"actions": [action("A")]}])
        self.coder = QueueModel([{"edits": [{"old": "ROOT", "new": "PROOF"}]}])
        session = self.session(calls=2, output_tokens=15, tokens_per_call=10)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "verified", "stdout": "verified", "stderr": "", "errors": 0}):
            root = State("ROOT", "proof_failed", "")
            steps = session.plan(root)
            session.propose(root, steps[0]["instruction"])
        self.assertEqual(len(self.planner.calls), 1)
        self.assertEqual(len(self.coder.calls), 1)
        self.assertEqual(self.coder.calls[0][1], 8)
        self.assertEqual(session.output_tokens, 14)
        self.assertEqual(session.role_usage["planner"]["completion_tokens"], 7)
        self.assertTrue((session.directory / "proof.rs").exists())
        summary = session.summary("bestfs", "solved")["search"]
        self.assertEqual(summary["proposals"], 1)
        self.assertEqual(summary["max_depth"], 1)
        self.assertEqual(summary["max_fanout"], 1)
        self.assertEqual(summary["first_solve"]["calls"], 2)
        self.assertEqual(summary["first_solve"]["verifier_calls"], 1)
        self.assertTrue(all("elapsed" in e and "iteration" in e for e in session.events))
        with self.assertRaises(Exhausted):
            session.ask("coder", "over budget")

    def test_failed_calls_reserve_tokens_and_are_durable(self):
        self.planner = QueueModel([InferenceError("server unavailable")])
        session = self.session(tokens_per_call=10)
        with self.assertRaises(InferenceError):
            session.ask("planner", "prompt")
        self.assertEqual(session.output_tokens, 10)
        self.assertEqual(session.role_usage["planner"]["reserved_tokens"], 10)
        saved = json.loads((session.directory / "call-1.json").read_text())
        self.assertEqual(saved["status"], "inference_error")

    def test_verifier_budget_and_cache(self):
        session = self.session(verifier_calls=1)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "failed", "stdout": "not proved", "stderr": "", "errors": 1}) as verify:
            root = session.evaluate("ROOT")
            duplicate = session.evaluate("ROOT", root)
            self.assertEqual(duplicate.status, "duplicate")
            session.reuse_cached = True
            cached = session.evaluate("ROOT", State("different", "proof_failed", ""))
            self.assertEqual(cached.status, "proof_failed")
            with self.assertRaises(Exhausted):
                session.evaluate("NEW", root)
            self.assertEqual(verify.call_count, 1)
            with self.assertRaisesRegex(Exhausted, "verifier_budget"):
                session.ask("planner", "cannot check another candidate")

    def test_guard_rejections_never_reach_verifier(self):
        session = self.session()
        with patch("verus_search.engine.guard", return_value={
            "status": "rejected", "stderr": "Changed requires"}), \
             patch("verus_search.engine.verify") as verify:
            self.assertEqual(session.evaluate("BAD").status, "unsafe_edit")
            verify.assert_not_called()
        self.assertEqual(session.verifier_calls, 0)

    def test_deadline_is_enforced_before_calls(self):
        session = self.session(seconds=1)
        session.started -= 2
        with self.assertRaises(Exhausted):
            session.ask("planner", "deadline")
        self.assertEqual(session.calls, 0)

    def test_deadline_expiring_inside_verifier_does_not_count_as_solved(self):
        session = self.session(seconds=1)

        def verify(*args):
            session.started -= 2
            return {"status": "verified", "stdout": "verified", "stderr": "", "errors": 0}

        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", side_effect=verify):
            state = session.evaluate("PROOF")
        self.assertEqual(state.status, "deadline_exceeded")
        self.assertIsNone(session.solved)
        self.assertFalse((session.directory / "proof.rs").exists())

    def test_context_limit_is_zero_generated_tokens_and_preserves_its_status(self):
        self.planner = QueueModel([ContextLimit("context overflow before generation")])
        session = self.session()
        with self.assertRaises(ContextLimit):
            session.ask("planner", "prompt")
        self.assertEqual(session.calls, 1)
        self.assertEqual(session.output_tokens, 0)
        self.assertEqual(session.role_usage["planner"]["reserved_tokens"], 0)

    def test_nonfinal_response_never_becomes_a_proof(self):
        self.planner = QueueModel([{"actions": [action("A")]}])
        original = self.planner.generate

        def truncated(*args):
            return dict(original(*args), finish_reason="length")

        self.planner.generate = truncated
        session = self.session()
        with self.assertRaisesRegex(InvalidModelOutput, "Nonfinal"):
            session.ask("planner", "prompt")
        self.assertEqual(session.output_tokens, 7)
        self.assertIsNone(session.solved)

    def test_hierarchy_proves_helpers_before_full_file_and_freezes_them(self):
        self.planner = QueueModel([{
            "helpers": [{"name": "godel_subgoal_0", "depends_on": [], "statement": "true"}],
            "integration": "call helper",
        }])
        self.coder = QueueModel([
            {"edits": [{"old": "ROOT", "new": "ROOT HELPER"}]},
            {"edits": [{"old": "ROOT", "new": "PROOF"}]},
        ])
        session = self.session()
        configs = []

        def verify(config, row, path, timeout):
            configs.append(config)
            return {"status": "verified", "stdout": "verified", "stderr": "", "errors": 0}

        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}) as guard, \
             patch("verus_search.engine.verify", side_effect=verify):
            hierarchical(session, State("ROOT", "proof_failed", ""))
        self.assertIn("--verify-function", configs[0]["verifiers"]["VeruSAGE-Bench"]["args"])
        self.assertEqual(configs[1]["verifiers"]["VeruSAGE-Bench"]["args"], [])
        self.assertEqual(session.solved.source, "PROOF HELPER")
        self.assertTrue(any("freeze-helpers" in call.args[0] for call in guard.call_args_list))

    def test_hierarchy_failed_helper_is_not_success_or_used_by_final_goal(self):
        self.planner = QueueModel([{
            "helpers": [{"name": "godel_subgoal_0", "depends_on": [], "statement": "true"}],
            "integration": "call helper",
        }])
        self.coder = QueueModel([{"edits": [{"old": "ROOT", "new": "ROOT HELPER"}]}])
        session = self.session(repairs=0)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "failed", "stdout": "not proved", "stderr": "", "errors": 1}):
            hierarchical(session, State("ROOT", "proof_failed", ""))
        self.assertIsNone(session.solved)
        self.assertEqual(len(self.coder.calls), 1)
        self.assertEqual(session.events[-1]["kind"], "unproved_subgoal")

    def test_iteration_phase_and_sibling_attempts_are_measured_not_inferred(self):
        self.coder = QueueModel([
            {"edits": [{"old": "ROOT", "new": "A"}]},
            {"edits": [{"old": "ROOT", "new": "B"}]},
        ])
        session = self.session()
        root = State("ROOT", "proof_failed", "")
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "failed", "stdout": "", "stderr": "", "errors": 1}):
            session.iteration("tree")
            session.propose(root, "first")
            session.phase = "rollout"
            session.propose(root, "second")
        observed = session.summary("mcts", "unsolved")["search"]
        self.assertEqual(observed["iterations"], 1)
        self.assertEqual(observed["proposals"], 2)
        self.assertEqual(observed["sibling_proposals"], 1)
        self.assertEqual(observed["rollout_proposals"], 1)
        self.assertIsNone(observed["first_solve"])

    def test_invalid_prior_is_rejected_not_silently_defaulted(self):
        self.planner = QueueModel([{"actions": [action("A", float("nan"))]}])
        session = self.session()
        self.assertEqual(session.plan(State("ROOT", "proof_failed", "")), [])
        self.assertEqual(session.events[-1]["kind"], "invalid_plan")


class ProtocolTests(unittest.TestCase):
    def test_reasoning_is_not_executed_and_truncation_not_accepted(self):
        self.assertEqual(final_json('<think>bad code</think>\n```json\n{"edits":[]}\n```'),
                         {"edits": []})
        with self.assertRaises(ValueError):
            final_json('<think>{"edits":[]}')
        with self.assertRaises(ValueError):
            final_json('explanation {"edits":[]}')

    def test_exact_edits_reject_ambiguous_and_empty_patches(self):
        self.assertEqual(apply_edits("abc", {"edits": [{"old": "b", "new": "x"}]}), "axc")
        for source, value in (("aa", {"edits": [{"old": "a", "new": "b"}]}),
                              ("a", {"edits": []}),
                              ("a", {"edits": [{"old": "a", "new": "a"}]})):
            with self.assertRaises(ValueError):
                apply_edits(source, value)

    def test_limit_validation(self):
        for kwargs in ({"calls": 0}, {"calls": True}, {"seconds": float("inf")},
                       {"rollout_depth": -1}, {"exploration": float("nan")}):
            with self.assertRaises(ValueError):
                Limits(**kwargs)


if __name__ == "__main__":
    unittest.main()
