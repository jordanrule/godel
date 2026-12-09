import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verus_search.core import guard, read_jsonl, save_json, verify, write_jsonl
from verus_search.engine import Limits, Session, State
from verus_search.experiment import summarize, validate_plan
from verus_search.feedback import categories, fingerprint, focused_feedback, solver_guidance
from verus_search.focus import ast_context
from verus_search.inference import ContextLimit
from verus_search.library import Library, words
from verus_search.reporting import report
from verus_search.strategies import restart_repair
import test_tasks_reporting as reporting_fixtures
from test_strategies import FakeLibrary, QueueModel, ROOT
from test_verification import CONFIG, GUARD, VERUS


class FeedbackTests(unittest.TestCase):
    def test_diagnostic_rules_are_specific(self):
        examples = {
            "type_mismatch": "error[E0308]: mismatched types\nexpected `nat`, found `int`",
            "outer_generic": "error[E0401]: can't use generic parameters from outer item",
            "missing_trigger": "error: Could not automatically infer triggers for this quantifer.",
            "invalid_trigger": "error: triggers cannot contain let/forall/exists/lambda/choose",
            "proof_reveal": "error: reveal/fuel statements require a spec-mode function",
        }
        for expected, text in examples.items():
            with self.subTest(expected=expected):
                self.assertIn(expected, categories(text))
                self.assertTrue(focused_feedback(text))
        self.assertEqual(focused_feedback("error: assertion failed"), "")
        self.assertEqual(fingerprint("compiler_failed", "at a.rs:2\nerror: mismatched types\n"),
                         fingerprint("compiler_failed", "at b.rs:9\nerror: mismatched types\n"))

    def test_solver_guidance_matches_goal_surface(self):
        self.assertIn("nonlinear_arith", solver_guidance("ensures x*x == y"))
        self.assertIn("pointwise", solver_guidance("s: Seq<int>"))
        self.assertIn("s.contains(x)", solver_guidance("s: Set<int>"))
        self.assertEqual(solver_guidance("ensures x > 0"), "")

    def test_ladder_changes_exactly_one_component_and_requires_control(self):
        plan = json.loads(Path("configs/qwen-improvements.json").read_text())
        validate_plan(plan)
        for bad in (
            {**plan, "arms": plan["arms"][1:]},
            {**plan, "arms": [plan["arms"][0], plan["arms"][2]]},
            {**plan, "arms": plan["arms"] + [plan["arms"][-1]]},
        ):
            with self.assertRaises(ValueError):
                validate_plan(bad)


class TypedRetrievalTests(unittest.TestCase):
    def library(self):
        library = Library.__new__(Library)
        signatures = [
            ("seq_ext", "proof fn seq_ext<A>(s: Seq<A>, t: Seq<A>) ensures s =~= t,"),
            ("set_ext", "proof fn set_ext<A>(s: Set<A>, t: Set<A>) ensures s =~= t,"),
            ("integer_mod", "proof fn integer_mod(x: int, y: int) ensures x % y < y,"),
            ("membership", "proof fn membership<A>(s: Set<A>, x: A) ensures s.contains(x),"),
        ]
        library.entries = [{"suite": "VeruSAGE-Bench", "name": name, "signature": signature,
                            "module": "vstd::fixture", "scope": ""}
                           for name, signature in signatures]
        library.token_sets = [words(entry["signature"]) for entry in library.entries]
        return library

    def test_collections_and_generic_arguments_must_be_jointly_compatible(self):
        library = self.library()
        for source, expected, excluded in (
            ("proof fn goal(s: Seq<int>, t: Seq<int>) ensures s =~= t,", "seq_ext", "set_ext"),
            ("proof fn goal(s: Set<int>, t: Set<int>) ensures s =~= t,", "set_ext", "seq_ext"),
            ("proof fn goal(s: Set<int>, x: int) ensures s.contains(x),", "membership", "seq_ext"),
        ):
            entries = library.retrieve_typed("VeruSAGE-Bench", source)
            self.assertIn(expected, [e["name"] for e in entries])
            self.assertNotIn(excluded, [e["name"] for e in entries])
            self.assertTrue(all(entry in library.entries for entry in entries))

    def test_unknown_types_fail_closed_without_fabricated_lemmas(self):
        self.assertEqual(self.library().retrieve_typed(
            "VeruSAGE-Bench", "proof fn goal(s: Unknown) ensures mystery(s),"), [])

    def test_receiver_generic_parameters_bind_with_other_arguments(self):
        library = self.library()
        entry = {"suite": "VeruSAGE-Bench", "name": "contains",
                 "signature": "spec fn contains(self, a: A) -> bool",
                 "module": "vstd::seq", "scope": "impl < A > for Seq < A >"}
        library.entries = [entry]
        self.assertEqual(library.retrieve_typed("VeruSAGE-Bench",
                         "proof fn goal(s: Seq<int>, x: int) ensures s.contains(x),"), [entry])
        self.assertEqual(library.retrieve_typed("VeruSAGE-Bench",
                         "proof fn goal(s: Seq<int>, x: bool) ensures s.contains(x),"), [])


class ExperimentTests(unittest.TestCase):
    def fixture(self, root):
        plan = {"methods": ["bestfs"], "arms": [
            {"name": "control", "features": {}},
            {"name": "compiler", "features": {"compiler_feedback": True}},
        ]}
        save_json(root / "plan.json", plan)
        for arm in plan["arms"]:
            directory = root / arm["name"]
            meta = reporting_fixtures.ReportingTests().fixture(directory)
            meta["config"]["features"] = arm["features"]
            meta["search_elapsed_seconds"] = 1.0
            save_json(directory / "provenance.json", meta)
            report([directory], directory / "report")

    def test_complete_comparison_is_validated_and_immutable(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            summarize(root)
            comparison = json.loads((root / "comparison.json").read_text())
            self.assertEqual([r["arm"] for r in comparison["summary"]], ["control", "compiler"])
            self.assertTrue(all(r["selected"] == 2 for r in comparison["summary"]))
            with self.assertRaises(FileExistsError):
                summarize(root)

    def test_comparison_rejects_missing_rows_mismatched_metadata_or_stale_reports(self):
        for change in ("missing-row", "different-budget", "stale-report"):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                self.fixture(root)
                if change == "missing-row":
                    rows = read_jsonl(root / "compiler/results.jsonl")
                    write_jsonl(root / "compiler/results.jsonl", rows[:1])
                elif change == "different-budget":
                    meta = json.loads((root / "compiler/provenance.json").read_text())
                    meta["limits"]["calls"] += 1
                    save_json(root / "compiler/provenance.json", meta)
                else:
                    saved = root / "compiler/report/comparison.json"
                    value = json.loads(saved.read_text())
                    value["summary"][0]["solved"] = 99
                    save_json(saved, value)
                with self.assertRaises(ValueError):
                    summarize(root)
                self.assertFalse((root / "comparison.json").exists())

    def test_logical_validity_excludes_original_checks_and_duplicate_proposals(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            reporting_fixtures.ReportingTests().fixture(root / "run")
            rows = read_jsonl(root / "run/results.jsonl")
            for row in rows:
                row["candidate_statuses"] = {"proof_failed": 8, "compiler_failed": 2}
                row["generated_candidate_statuses"] = {"proof_failed": 1, "compiler_failed": 2}
                row["event_counts"] = {"duplicate": 3}
            write_jsonl(root / "run/results.jsonl", rows)
            report([root / "run"], root / "report")
            summary = json.loads((root / "report/comparison.json").read_text())["summary"][0]
            self.assertEqual(summary["generated_checked"], 6)
            self.assertEqual(summary["generated_logical_checks"], 2)
            self.assertEqual(summary["duplicates"], 6)


@unittest.skipUnless(GUARD.is_file() and VERUS.is_file(), "Build pinned guard/Verus")
class RealImprovementTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def source(self, name, text):
        path = self.root / name
        path.write_text(text)
        return path

    def test_ast_context_keeps_specs_types_contracts_and_target_but_not_proof_bodies(self):
        source = """#![allow(unused_imports)]
use vstd::prelude::*;
fn main() {}
verus! {
struct Data { value: int }
spec fn value(d: Data) -> int { d.value }
proof fn helper(d: Data) requires value(d) > 0, ensures value(d) >= 0,
{ assert(777 == 777); }
proof fn unused() { assert(888 == 888); }
proof fn target(d: Data) requires value(d) > 0, ensures value(d) >= 0,
{ helper(d); }
}"""
        path = self.source("context.rs", source)
        text = ast_context(path, "target", 10000, str(GUARD), 10)
        for required in ("struct Data", "spec fn value", "proof fn helper", "helper (d)",
                         "ensures", "allow (unused_imports)"):
            self.assertIn(required, text)
        self.assertNotIn("777", text)
        self.assertNotIn("888", text)
        self.assertNotIn("fn unused", text)
        self.assertIn("PROMPT ONLY", text)
        self.assertEqual(path.read_text(), source)
        with self.assertRaises(ContextLimit):
            ast_context(path, "target", 100, str(GUARD), 10)

    def test_ast_export_handles_impls_modules_attributes_and_generic_types(self):
        source = """use vstd::prelude::*;
verus! {
struct Boxed<A> { value: A }
impl<A> Boxed<A> {
    pub open spec fn get(self) -> A { self.value }
    proof fn other(self) ensures self.get() == self.value, { assert(777 == 777); }
    proof fn target(self) ensures self.get() == self.value, { self.other(); }
}
mod inner {
    spec fn unrelated() -> bool { true }
}
}"""
        path = self.source("impl.rs", source)
        text = ast_context(path, "target", 10000, str(GUARD), 10)
        self.assertIn("impl < A >", text)
        self.assertIn("self . value", text)
        self.assertIn("proof fn other", text)
        self.assertNotIn("777", text)
        self.assertNotIn("unrelated", text)

    def test_compiler_regressions_repair_under_original_contract_guard(self):
        fixtures = (
            ("mismatch", "proof fn target(x: nat) -> (r: nat) ensures r == x,",
             "let r: int = x as int; r", "x", "type_mismatch"),
            ("missing-trigger", "proof fn target() ensures true,",
             "assert forall|x: int| x > 0 || x <= 0 by {};",
             "assert(true);", "missing_trigger"),
            ("invalid-trigger", "proof fn target(f: spec_fn(spec_fn(int) -> int, int) -> int) ensures true,",
             "assert forall|x: int| #[trigger] f(|y: int| y, x) == f(|y: int| y, x) by {};",
             "assert(true);",
             "invalid_trigger"),
            ("outer-generic", "proof fn target<A>(x: A) ensures true,",
             "fn helper(x: A) {}",
             "assert(x == x);", "outer_generic"),
        )
        for name, signature, broken, fixed, expected in fixtures:
            with self.subTest(name=name):
                original = "use vstd::prelude::*;\nfn main() {}\nverus! {\n" + signature + "\n{}\n}"
                config = copy.deepcopy(CONFIG)
                config["features"] = {"compiler_feedback": True}
                task = {"input": original, "id": "synthetic__target",
                        "suite": "VeruSAGE-Bench", "family": "synthetic"}
                coder = QueueModel(["```rust\n" + fixed + "\n```"])
                session = Session(config, task, {"coder": coder}, FakeLibrary(),
                                  self.root / name, Limits(), 42)
                bad = original.replace("\n{}\n", "\n{" + broken + "}\n")
                state = session.evaluate(bad, State(original, "proof_failed", ""))
                self.assertEqual(state.status, "compiler_failed", state.feedback)
                self.assertIn(expected, categories(state.feedback), state.feedback)
                repaired = session.propose(state, "Repair only the compiler error.")
                self.assertEqual(repaired.status, "verified", repaired.feedback)
                self.assertIn("Focused repair guidance", coder.calls[0][0])
                self.assertEqual(session.events[-1]["guard"]["status"], "accepted")
                statuses = session.summary("fixture", "solved")["generated_candidate_statuses"]
                self.assertEqual(statuses, {"compiler_failed": 1, "verified": 1})

    def test_sequence_set_membership_and_nonlinear_guidance_fixtures(self):
        fixtures = (
            ("sequence", "proof fn target(s: Seq<int>, t: Seq<int>)\n"
             "requires s.len() == t.len(), forall|i: int| 0 <= i < s.len() ==> s[i] == t[i],\n"
             "ensures s =~= t,",
             "assert(s =~= t);"),
            ("set", "proof fn target(s: Set<int>, t: Set<int>)\n"
             "requires forall|x: int| s.contains(x) <==> t.contains(x),\nensures s =~= t,",
             "assert(s =~= t);"),
            ("membership", "proof fn target(s: Set<int>, x: int)\n"
             "requires forall|y: int| #[trigger] s.contains(y),\nensures s.contains(x),",
             "assert(s.contains(x));"),
            ("nonlinear", "proof fn target(x: int, y: int)\n"
             "ensures (x+y)*(x+y) == x*x + 2*x*y + y*y,",
             "assert((x+y)*(x+y) == x*x + 2*x*y + y*y) by (nonlinear_arith);"),
        )
        for name, signature, proof in fixtures:
            with self.subTest(name=name):
                original = "use vstd::prelude::*;\nfn main() {}\nverus! {\n" + signature + "\n{}\n}"
                before = self.source(name + "-original.rs", original)
                after = self.source(name + "-proof.rs", original.replace("\n{}\n", "\n{" + proof + "}\n"))
                self.assertEqual(guard(before, after, str(GUARD), 10)["status"], "accepted")
                outcome = verify(CONFIG, {"suite": "VeruSAGE-Bench"}, after)
                self.assertEqual(outcome["status"], "verified", outcome)


class AdaptiveTests(unittest.TestCase):
    def test_first_restart_matches_direct_and_repeated_diagnostics_skip_repair(self):
        with tempfile.TemporaryDirectory() as tmp:
            config = copy.deepcopy(CONFIG)
            config["features"] = {"adaptive_restarts": True}
            coder = QueueModel([
                "```rust\nassert(1 == 2);\n```",
                "```rust\nassert(2 == 3);\n```",
                "```rust\nassert(3 == 4);\n```",
                "```rust\nassert(4 == 5);\n```",
            ])
            task = {"input": ROOT, "id": "test__tgt", "suite": "VeruSAGE-Bench", "family": "test"}
            session = Session(config, task, {"coder": coder}, FakeLibrary(),
                              Path(tmp) / "attempt", Limits(branches=3, repairs=1), 42)
            with patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
                 patch("verus_search.engine.verify", return_value={
                     "status": "failed", "stdout": "", "stderr": "error: assertion failed", "errors": 1}):
                restart_repair(session, State(ROOT, "proof_failed", ""))
            events = [e for e in session.events if e["kind"] == "proposal"]
            self.assertEqual(events[0]["instruction"],
                             "Complete the TARGET proof using the supplied definitions and contracts.")
            self.assertEqual(len(events), 4)  # 3 starts, only the first receives a repair.
            self.assertTrue(any(e.get("reason") == "repeated_diagnostic" for e in session.events))
            self.assertEqual(session.calls, 4)
            self.assertIsNone(session.solved)


if __name__ == "__main__":
    unittest.main()
