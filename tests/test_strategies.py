import json
import math
import shutil
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verus_search.core import answer_text, code_block
from verus_search.focus import find_target, function_span, root_insertion, slice_context, target_chunk
from verus_search.engine import (
    Exhausted, InvalidModelOutput, Limits, Session, State, diagnostic_excerpt, parse_actions,
    repair_instruction,
)
from verus_search.inference import ContextLimit, InferenceError, InferenceTimeout
from verus_search.knowledge import systems_guidance
from verus_search.strategies import (
    APPROACHES, bestfs, best_of_n, direct, hierarchical, hierarchical_fallback, mcts, parse_helpers, restart_repair, uct,
)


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

    def test_hierarchy_plan_parsing_keeps_order_and_rejects_existing_names(self):
        text = ("godel_subgoal_0: first lemma\ngodel_subgoal_1 - second lemma\n"
                "INTEGRATION: use both")
        helpers, integration = parse_helpers(text, 3, "")
        self.assertEqual([h["name"] for h in helpers], ["godel_subgoal_0", "godel_subgoal_1"])
        self.assertEqual(integration, "use both")
        self.assertEqual(len(parse_helpers(text, 1, "")[0]), 1)
        with self.assertRaises(InvalidModelOutput):
            parse_helpers(text, 3, "fn godel_subgoal_0() {} fn godel_subgoal_1() {}")


class FakeLibrary:
    def retrieve(self, *args, **kwargs):
        return []


class QueueModel:
    def __init__(self, values):
        self.values = iter(values)
        self.calls = []

    def generate(self, prompt, max_tokens, seed, timeout, temperature):
        self.calls.append((prompt, max_tokens, seed, timeout))
        value = next(self.values)
        if isinstance(value, Exception):
            raise value
        return {"content": value, "usage": {"prompt_tokens": 13, "completion_tokens": 7},
                "finish_reason": "stop"}


ROOT = "verus! {\nproof fn tgt()\n    ensures true,\n{\n}\n}"


def block(body, name="tgt"):
    return f"```rust\nproof fn {name}()\n    ensures true,\n{{ {body} }}\n```"


class SessionTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.config = {"guard": "guard", "verify_timeout": 10, "request_timeout": 10,
                       "verifiers": {"VeruSAGE-Bench": {"binary": "verus", "args": []}}}
        self.task = {"input": ROOT, "id": "test__tgt", "suite": "VeruSAGE-Bench", "family": "Anvil"}
        self.planner, self.coder = QueueModel([]), QueueModel([])

    def session(self, **limits):
        return Session(self.config, self.task, {"planner": self.planner, "coder": self.coder},
                       FakeLibrary(), Path(self.tmp.name) / "attempt", Limits(**limits), 42)

    def test_role_routing_and_exact_token_budget(self):
        self.planner = QueueModel(["1.0 | step A"])
        self.coder = QueueModel([block("assert(true);")])
        session = self.session(calls=2, output_tokens=15, tokens_per_call=10, planner_tokens=10)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "verified", "stdout": "verified", "stderr": "", "errors": 0}):
            root = State(ROOT, "proof_failed", "")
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
        session = self.session(planner_tokens=10)
        with self.assertRaises(InferenceError):
            session.ask("planner", "prompt")
        self.assertEqual(session.output_tokens, 10)
        self.assertEqual(session.role_usage["planner"]["reserved_tokens"], 10)
        saved = json.loads((session.directory / "call-1.json").read_text())
        self.assertEqual(saved["status"], "inference_error")

    def test_direct_is_exactly_one_coder_call_and_no_planner_or_repair(self):
        self.coder = QueueModel([block("assert(true);")])
        session = self.session()
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "failed", "stdout": "", "stderr": "assertion failed", "errors": 1}):
            direct(session, State(ROOT, "proof_failed", ""))
        self.assertEqual(session.calls, 1)
        self.assertEqual(session.role_usage["coder"]["calls"], 1)
        self.assertNotIn("planner", session.role_usage)
        self.assertEqual(session.verifier_calls, 1)
        self.assertIsNone(session.solved)

    def test_restarts_are_diverse_from_original_and_repairs_match_failure_class(self):
        self.coder = QueueModel([block(f"assert({i} == {i});") for i in range(4)])
        session = self.session(branches=2, repairs=1)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.verify", side_effect=[
                 {"status": "failed", "stdout": "", "stderr": "missing symbol", "errors": None},
                 {"status": "failed", "stdout": "", "stderr": "bad premise", "errors": 1},
                 {"status": "failed", "stdout": "", "stderr": "bad witness", "errors": 1},
                 {"status": "verified", "stdout": "", "stderr": "", "errors": 0},
             ]):
            restart_repair(session, State(ROOT, "proof_failed", ""))
        proposals = [e for e in session.events if e["kind"] == "proposal"]
        self.assertEqual(proposals[0]["parent_sha256"], proposals[2]["parent_sha256"])
        self.assertNotEqual(proposals[0]["instruction"], proposals[2]["instruction"])
        self.assertIn("name resolution", proposals[1]["instruction"])
        self.assertIn("logical obligation", proposals[3]["instruction"])
        self.assertIn("Previous attempts failed", proposals[2]["instruction"])
        self.assertNotIn("planner", session.role_usage)
        self.assertEqual(session.calls, 4)
        self.assertIsNotNone(session.solved)

    def test_new_searches_never_verify_rejected_candidates(self):
        self.coder = QueueModel([block("assume(false);")] * 2)
        session = self.session(branches=2, repairs=1)
        with patch("verus_search.engine.guard", return_value={
            "status": "rejected", "stderr": "New trusted construct"}), \
             patch("verus_search.engine.verify") as verify:
            restart_repair(session, State(ROOT, "proof_failed", ""))
        verify.assert_not_called()
        self.assertEqual(len(self.coder.calls), 2)
        self.assertIsNone(session.solved)

    def test_timeout_at_wall_deadline_is_not_an_inference_outage(self):
        session = self.session(seconds=1, tokens_per_call=10)

        def timeout(*args):
            session.started -= 2
            raise InferenceTimeout("generation", True)

        self.coder.generate = timeout
        with self.assertRaisesRegex(Exhausted, "wall_time"):
            session.ask("coder", "prompt")
        self.assertEqual(session.output_tokens, 10)
        self.assertEqual(session.events[-1]["kind"], "wall_time")
        saved = json.loads((session.directory / "call-1.json").read_text())
        self.assertEqual(saved["status"], "wall_time")
        self.assertEqual(saved["stage"], "generation")

    def test_request_timeout_before_deadline_is_distinct_and_not_retried(self):
        self.coder = QueueModel([InferenceTimeout("generation", True)])
        session = self.session(tokens_per_call=10)
        with self.assertRaisesRegex(Exhausted, "request_timeout"):
            session.ask("coder", "prompt")
        self.assertEqual(len(self.coder.calls), 1)
        self.assertEqual(session.role_usage["coder"]["reserved_tokens"], 10)
        self.assertEqual(session.events[-1]["kind"], "request_timeout")

    def test_pregeneration_timeouts_record_zero_generated_tokens(self):
        self.coder = QueueModel([InferenceTimeout("slot admission", False, .01)])
        session = self.session(tokens_per_call=10)
        with self.assertRaisesRegex(Exhausted, "request_timeout"):
            session.ask("coder", "prompt")
        self.assertEqual(session.calls, 1)
        self.assertEqual(session.output_tokens, 0)
        self.assertEqual(session.role_usage["coder"]["reserved_tokens"], 0)
        self.assertEqual(session.events[-1]["queue_seconds"], .01)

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
        self.planner = QueueModel(["1.0 | A"])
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
        self.planner = QueueModel(["godel_subgoal_0: true\nINTEGRATION: call helper"])
        self.coder = QueueModel([block("", "godel_subgoal_0"), block("godel_subgoal_0();")])
        session = self.session()
        configs = []

        def verify(config, row, path, timeout):
            configs.append(config)
            return {"status": "verified", "stdout": "verified", "stderr": "", "errors": 0}

        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}) as guard, \
             patch("verus_search.engine.verify", side_effect=verify):
            hierarchical(session, State(ROOT, "proof_failed", ""))
        self.assertIn("--verify-function", configs[0]["verifiers"]["VeruSAGE-Bench"]["args"])
        self.assertEqual(configs[1]["verifiers"]["VeruSAGE-Bench"]["args"], [])
        self.assertIn("proof fn godel_subgoal_0", session.solved.source)
        self.assertIn("{ godel_subgoal_0(); }", session.solved.source)
        self.assertTrue(any("freeze-helpers" in call.args[0] for call in guard.call_args_list))

    def test_hierarchy_failed_helper_is_not_success_or_used_by_final_goal(self):
        self.planner = QueueModel(["godel_subgoal_0: true\nINTEGRATION: call helper"])
        self.coder = QueueModel([block("", "godel_subgoal_0")])
        session = self.session(repairs=0)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "failed", "stdout": "not proved", "stderr": "", "errors": 1}):
            hierarchical(session, State(ROOT, "proof_failed", ""))
        self.assertIsNone(session.solved)
        self.assertEqual(len(self.coder.calls), 1)
        self.assertEqual(session.events[-1]["kind"], "unproved_subgoal")

    def test_iteration_phase_and_sibling_attempts_are_measured_not_inferred(self):
        self.coder = QueueModel([block("assert(true);"), block("assert(1 == 1);")])
        session = self.session()
        root = State(ROOT, "proof_failed", "")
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

    def test_unparseable_plan_is_recorded_not_defaulted(self):
        self.planner = QueueModel(["I could not decide."])
        session = self.session()
        self.assertEqual(session.plan(State(ROOT, "proof_failed", "")), [])
        self.assertEqual(session.events[-1]["kind"], "invalid_plan")

    def test_body_only_reply_keeps_original_signature(self):
        session = self.session()
        old = target_chunk(ROOT, session.target)
        rebuilt = session.rebuild(old, "assert(true);")
        self.assertTrue(rebuilt.startswith(old[:old.index("{")]))
        full = session.rebuild(old, "proof fn aux() {}\n\nproof fn " + session.target + "(x: int) { assert(true); }")
        self.assertIn("proof fn aux", full)
        self.assertNotIn("x: int", full)

    def test_reply_without_code_block_is_invalid(self):
        self.coder = QueueModel(["no code here"])
        session = self.session()
        root = State(ROOT, "proof_failed", "")
        self.assertEqual(session.propose(root, "go").status, "invalid_output")
        self.assertEqual(session.events[-1]["kind"], "invalid_candidate")


class ProtocolTests(unittest.TestCase):
    def test_reasoning_is_not_executed_and_truncation_not_accepted(self):
        self.assertEqual(answer_text("<think>bad code</think>\n```rust\nfn a() {}\n```"),
                         "```rust\nfn a() {}\n```")
        with self.assertRaises(ValueError):
            answer_text("<think>```rust\nfn a() {}\n```")
        self.assertEqual(code_block("text ```rust\nfn a() {}\n``` more ```\nfn b() {}\n```"),
                         "fn b() {}")
        with self.assertRaises(ValueError):
            code_block("fn a() {}")

    def test_plan_parsing_accepts_priors_ranks_and_rejects_prose(self):
        actions = parse_actions("0.8 | induct on the length\n1. 0.2: unfold it", 3)
        self.assertEqual([a["instruction"] for a in actions], ["induct on the length", "unfold it"])
        self.assertAlmostEqual(sum(a["prior"] for a in actions), 1)
        ranked = parse_actions("1. first idea\n2. second idea", 3)
        self.assertGreater(ranked[0]["prior"], ranked[1]["prior"])
        self.assertEqual(parse_actions("no ideas", 3), [])

    def test_target_location_handles_match_in_ensures_and_empty_body_fallback(self):
        source = ("verus! {\nspec fn f() -> bool { true }\nfn g(x: u8) -> (o: Option<u8>)\n"
                  "    ensures match o { None => true, Some(v) => v == x },\n{\n    Some(x)\n}\n"
                  "proof fn last()\n    ensures true,\n{\n}\n}")
        self.assertTrue(target_chunk(source, "g").rstrip().endswith("Some(x)\n}"))
        self.assertEqual(find_target("task__g", source), "g")
        self.assertEqual(find_target("task__missing", source), "last")
        self.assertIsNone(function_span(source, "absent"))

    def test_context_slice_keeps_target_and_dependencies_and_drops_unrelated(self):
        source = ("verus! {\nspec fn needed() -> bool { true }\n"
                  + "spec fn unrelated() -> bool { " + "false && " * 200 + "false }\n"
                  + "proof fn tgt()\n    ensures needed(),\n{\n}\n}")
        sliced = slice_context(source, "tgt", 400)
        self.assertIn("spec fn needed", sliced)
        self.assertIn("proof fn tgt", sliced)
        self.assertNotIn("unrelated", sliced)

    def test_dependency_slice_follows_more_than_two_hops_and_preserves_imports(self):
        source = ("verus! {\nuse vstd::seq::*;\n"
                  "spec fn third() -> bool { true }\n"
                  "spec fn second() -> bool { third() }\n"
                  "spec fn first() -> bool { second() }\n"
                  "proof fn tgt() ensures first(), {}\n"
                  "spec fn unrelated() -> bool { " + "false && " * 200 + "false }\n}")
        sliced = slice_context(source, "tgt", 500)
        for required in ("use vstd::seq::*", "fn first", "fn second", "fn third", "fn tgt"):
            self.assertIn(required, sliced)
        self.assertNotIn("fn unrelated", sliced)
        self.assertIn("omitted", sliced)

    def test_target_or_dependency_overflow_never_returns_truncated_code(self):
        target = "proof fn tgt() ensures true, {\n" + "assert(true);\n" * 100 + "}"
        with self.assertRaisesRegex(ContextLimit, "no required item was truncated"):
            slice_context("verus! {\n" + target + "\n}", "tgt", 100)
        source = ("verus! {\nspec fn needed() -> bool { " + "true && " * 100 + "true }\n"
                  "proof fn tgt() ensures needed(), {}\n}")
        with self.assertRaises(ContextLimit):
            slice_context(source, "tgt", 100)
        with self.assertRaises(ContextLimit):
            slice_context("no verus macro " * 100, "tgt", 100)

    def test_diagnostics_prioritize_errors_over_verbose_trigger_notes(self):
        raw = "note: triggers\n" + "verbose\n" * 1000 + "error[E0425]: missing lemma\n  --> x.rs:5\n"
        excerpt = diagnostic_excerpt(raw, 200)
        self.assertIn("missing lemma", excerpt)
        self.assertIn("abridged", excerpt)
        self.assertLessEqual(len(excerpt), 260)
        self.assertEqual(diagnostic_excerpt("error: small"), "error: small")

    def test_guidance_is_conditional_and_repair_classes_are_distinct(self):
        temporal = systems_guidance("proof fn tgt(p: TempPred<T>) ensures p.entails(p), {}")
        self.assertIn("every execution", temporal)
        self.assertIn("Prove existence before", temporal)
        self.assertNotIn("collection equality", temporal)
        self.assertIn("collection equality", systems_guidance("proof fn tgt(s: Seq<int>) {}"))
        self.assertIn("preservation", systems_guidance("invariant next"))
        instructions = {repair_instruction(State("", status, "")) for status in (
            "syntax_failed", "compiler_failed", "proof_failed", "timeout")}
        self.assertEqual(len(instructions), 4)
        self.assertEqual(len(set(APPROACHES)), len(APPROACHES))

    def test_limit_validation(self):
        for kwargs in ({"calls": 0}, {"calls": True}, {"seconds": float("inf")},
                       {"rollout_depth": -1}, {"exploration": float("nan")}):
            with self.assertRaises(ValueError):
                Limits(**kwargs)


if __name__ == "__main__":
    unittest.main()


class ReasoningQueueModel(QueueModel):
    """Replies with a finish reason; records the per-call reasoning override."""
    profile = {"reasoning": {"max_tokens": 4000}}

    def __init__(self, values):
        super().__init__([v for v, _ in values])
        self.finishes, self.reasoning = iter([f for _, f in values]), []

    def generate(self, prompt, max_tokens, seed, timeout, temperature, reasoning=None):
        reply = super().generate(prompt, max_tokens, seed, timeout, temperature)
        self.reasoning.append(reasoning)
        return dict(reply, finish_reason=next(self.finishes))


class RecoveryTests(SessionTests.__base__):
    def setUp(self):
        SessionTests.setUp(self)

    session = SessionTests.session

    def test_truncated_reply_is_retried_once_without_reasoning_and_counted(self):
        self.config["features"] = {"truncation_recovery": True}
        self.planner = ReasoningQueueModel([("cut", "length"), ("1.0 | A", "stop")])
        session = self.session()
        self.assertEqual(session.ask("planner", "prompt"), "1.0 | A")
        self.assertEqual(self.planner.reasoning, [None, {"enabled": False}])
        self.assertEqual(session.calls, 2)
        self.assertEqual(session.role_usage["planner"]["calls"], 2)
        self.assertIn("truncation_recovery", [e["kind"] for e in session.events])

    def test_recovery_happens_once_and_only_when_enabled(self):
        self.config["features"] = {"truncation_recovery": True}
        self.planner = ReasoningQueueModel([("cut", "length"), ("cut again", "length")])
        with self.assertRaisesRegex(InvalidModelOutput, "Nonfinal"):
            self.session().ask("planner", "prompt")
        shutil.rmtree(Path(self.tmp.name) / "attempt")
        self.config["features"] = {}
        self.planner = ReasoningQueueModel([("cut", "length")])
        session = self.session()
        with self.assertRaisesRegex(InvalidModelOutput, "Nonfinal"):
            session.ask("planner", "prompt")
        self.assertEqual(session.calls, 1)

    def test_recovery_respects_the_call_budget(self):
        self.config["features"] = {"truncation_recovery": True}
        self.planner = ReasoningQueueModel([("cut", "length")])
        session = self.session(calls=1)
        with self.assertRaisesRegex(InvalidModelOutput, "Nonfinal"):
            session.ask("planner", "prompt")
        self.assertEqual(session.calls, 1)

    def test_hierarchy_retries_rejected_helper_and_replans_after_failure(self):
        self.config["features"] = {"hierarchy_replan": True}
        self.planner = QueueModel([
            "godel_subgoal_0: false\nINTEGRATION: call helper",
            "godel_subgoal_1: true\nINTEGRATION: call helper",
        ])
        self.coder = QueueModel([
            "no code here",                               # rejected reply: retried from base
            block("", "godel_subgoal_0"),                 # proof fails; repairs=0 ends helper
            block("", "godel_subgoal_1"),                 # second plan's helper proves
            block("godel_subgoal_1();"),                  # assembly
        ])
        session = self.session(repairs=1, calls=12)

        def verify(config, row, path, timeout):
            text = Path(path).read_text()
            ok = "godel_subgoal_0" not in text
            return {"status": "verified" if ok else "failed", "stdout": "", "stderr": "e",
                    "errors": 0 if ok else 1}

        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}), \
             patch("verus_search.engine.verify", side_effect=verify):
            hierarchical(session, State(ROOT, "proof_failed", ""))
        kinds = [e["kind"] for e in session.events]
        self.assertIn("helper_retry", kinds)
        self.assertIn("unproved_subgoal", kinds)
        self.assertEqual(kinds.count("hierarchy_plan"), 2)
        self.assertIsNotNone(session.solved)
        self.assertIn("Earlier attempts", self.planner.calls[1][0])
        self.assertIn("godel_subgoal_1();", session.solved.source)

    def test_helper_rejected_on_last_attempt_after_a_proved_helper_is_not_proved(self):
        # Regression: the reset-to-base state (status helper_verified) must never be
        # returned as if the new helper were proved.
        self.config["features"] = {"hierarchy_replan": True}
        self.planner = QueueModel(["godel_subgoal_0: true\ngodel_subgoal_1: true\nINTEGRATION: x"])
        self.coder = QueueModel([block("", "godel_subgoal_0"), "no code", "no code"])
        session = self.session(repairs=1, calls=4, branches=2)
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}), \
             patch("verus_search.engine.verify", return_value={
                 "status": "verified", "stdout": "", "stderr": "", "errors": 0}), \
             self.assertRaises(Exhausted):  # the replanning call finds the budget spent
            hierarchical(session, State(ROOT, "proof_failed", ""))
        proved = [e["name"] for e in session.events if e["kind"] == "proved_subgoal"]
        self.assertEqual(proved, ["godel_subgoal_0"])
        self.assertIn({"kind": "unproved_subgoal", "name": "godel_subgoal_1",
                       "status": "invalid_output"},
                      [{k: e.get(k) for k in ("kind", "name", "status")} for e in session.events])
        self.assertIsNone(session.solved)


IMPL_ROOT = ("verus! {\nstruct S {}\n\n/// doc\nimpl S {\n    proof fn tgt()\n        ensures true,\n"
             "    {\n    }\n}\n}")


class HierarchyPlacementTests(unittest.TestCase):
    def test_helper_goes_before_the_enclosing_impl(self):
        at = root_insertion(IMPL_ROOT, "tgt")
        self.assertTrue(IMPL_ROOT[at:].startswith("/// doc\nimpl S {"))

    def test_root_target_keeps_insertion_before_its_attributes(self):
        source = "verus! {\nstruct S {}\n#[verifier::spinoff_prover]\nproof fn tgt()\n{\n}\n}"
        self.assertEqual(root_insertion(source, "tgt"), source.index("#[verifier"))
        self.assertEqual(root_insertion(source, "tgt"), function_span(source, "tgt")[0])


class FallbackTests(RecoveryTests):
    def run_fallback(self, session, verify):
        with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
             patch("verus_search.engine.command", return_value={"returncode": 0, "stderr": ""}), \
             patch("verus_search.engine.verify", side_effect=verify):
            hierarchical_fallback(session, State(ROOT, "proof_failed", ""))

    def test_attempt_solves_before_any_plan(self):
        self.coder = QueueModel([block("good();")])
        session = self.session(repairs=1, calls=6)
        self.run_fallback(session, lambda c, r, p, t: {
            "status": "verified", "stdout": "", "stderr": "", "errors": 0})
        self.assertIsNotNone(session.solved)
        self.assertEqual(self.planner.calls, [])
        self.assertIn({"kind": "solved_phase", "solved_by": "attempt"},
                      [{k: e.get(k) for k in ("kind", "solved_by")} for e in session.events])

    def test_failed_attempt_is_shown_to_the_planner_then_decomposed(self):
        self.config["features"] = {"hierarchy_replan": True}
        self.planner = QueueModel(["godel_subgoal_0: true\nINTEGRATION: call helper"])
        self.coder = QueueModel([block("stuck_step();"), block("", "godel_subgoal_0"),
                                 block("godel_subgoal_0();")])
        session = self.session(repairs=0, calls=6)

        def verify(config, row, path, timeout):
            ok = "stuck_step" not in Path(path).read_text()
            return {"status": "verified" if ok else "failed", "stdout": "",
                    "stderr": "" if ok else "error: assertion failed", "errors": 0 if ok else 1}

        self.run_fallback(session, verify)
        self.assertIsNotNone(session.solved)
        self.assertIn("stuck_step();", self.planner.calls[0][0])
        self.assertIn("A direct whole-proof attempt failed", self.planner.calls[0][0])
        kinds = [e["kind"] for e in session.events]
        self.assertIn("decompose", kinds)
        self.assertIn({"kind": "solved_phase", "solved_by": "decomposition"},
                      [{k: e.get(k) for k in ("kind", "solved_by")} for e in session.events])
