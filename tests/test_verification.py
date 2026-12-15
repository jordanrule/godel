import json
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from verus_search.core import command, guard, verify
from verus_search.engine import Limits, Session, State
from verus_search.strategies import hierarchical
from test_strategies import FakeLibrary, QueueModel


ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "configs/qwen-openrouter.json").read_text())
GUARD = ROOT / CONFIG["guard"]
VERUS = ROOT / CONFIG["verifiers"]["VeruSAGE-Bench"]["binary"]

HEADER = """use vstd::prelude::*;
fn main() {}
verus! {
proof fn target(x: int, y: int)
    ensures (x+y)*(x+y) == x*x + 2*x*y + y*y,
"""
GOAL = "(x+y)*(x+y) == x*x + 2*x*y + y*y"
ORIGINAL = HEADER + "{}\n}\n"
PROOF = HEADER + "{ assert(" + GOAL + ") by (nonlinear_arith); }\n}\n"
HELPER = ("proof fn godel_subgoal_0(x: int, y: int)\n"
          "    ensures " + GOAL + ",\n"
          "{ assert(" + GOAL + ") by (nonlinear_arith); }\n")
WITH_HELPER = HEADER + "{}\n" + HELPER + "}\n"
FINAL = HEADER + "{ godel_subgoal_0(x, y); }\n" + HELPER + "}\n"
SIGNATURE = HEADER.split("verus! {\n", 1)[1]
PROOF_FN = SIGNATURE + "{ assert(" + GOAL + ") by (nonlinear_arith); }"
FINAL_FN = SIGNATURE + "{ godel_subgoal_0(x, y); }"


class VerifierSummaryTests(unittest.TestCase):
    def test_subprocess_timeout_stops_owned_children_and_preserves_diagnostics(self):
        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp) / "child-continued"
            child = "import time; from pathlib import Path; time.sleep(.5); Path(" + repr(
                str(marker)) + ").write_text('solver work leaked')"
            parent = ("import subprocess,sys,time; "
                      f"subprocess.Popen([sys.executable, '-c', {child!r}]); "
                      "print('solver started', flush=True); time.sleep(10)")
            outcome = command([sys.executable, "-c", parent], timeout=.25)
            self.assertTrue(outcome["timeout"])
            self.assertIn("solver started", outcome["stdout"])
            time.sleep(.6)
            self.assertFalse(marker.exists())

    def test_requires_exit_zero_positive_obligations_and_zero_errors(self):
        config = {"verifiers": {"x": {"binary": "verus", "args": []}}, "verify_timeout": 1}
        cases = [
            (0, "verification results:: 1 verified, 0 errors", "verified"),
            (0, "verification results:: verified: 2 errors: 0", "verified"),
            (0, "verification results:: 0 verified, 0 errors", "failed"),
            (1, "verification results:: 1 verified, 0 errors", "failed"),
            (0, "verification results:: 1 verified, 1 errors", "failed"),
            (0, "", "failed"),
        ]
        for returncode, output, expected in cases:
            with self.subTest(output=output), patch("verus_search.core.command", return_value={
                "returncode": returncode, "stdout": output, "stderr": "",
            }):
                self.assertEqual(verify(config, {"suite": "x"}, "source.rs")["status"], expected)


@unittest.skipUnless(GUARD.is_file() and VERUS.is_file(), "Build pinned guard/Verus for real fixture tests")
class RealVerusTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.original = self.directory / "input.rs"
        self.original.write_text(ORIGINAL)

    def candidate(self, source):
        path = self.directory / "candidate.rs"
        path.write_text(source)
        return path

    def test_original_fails_and_guarded_real_proof_passes(self):
        self.assertEqual(verify(CONFIG, {"suite": "VeruSAGE-Bench"}, self.original)["status"], "failed")
        path = self.candidate(PROOF)
        self.assertEqual(guard(self.original, path, str(GUARD), 10)["status"], "accepted")
        outcome = verify(CONFIG, {"suite": "VeruSAGE-Bench"}, path)
        self.assertEqual(outcome["status"], "verified", outcome)

    def test_rejects_contract_exec_trust_and_spec_changes(self):
        for source in (
            ORIGINAL.replace(GOAL, "true"),
            ORIGINAL.replace("fn main() {}", "fn main() { let x = 1; }"),
            ORIGINAL.replace("{}\n}", "{ assume(false); }\n}"),
            ORIGINAL.replace("proof fn target", "spec fn bypass() -> bool { true }\nproof fn target"),
            ORIGINAL.replace("{}\n}", "{ #[verifier::external_body] proof fn bypass() {} }\n}"),
        ):
            with self.subTest(source=source):
                self.assertEqual(guard(self.original, self.candidate(source), str(GUARD), 10)["status"],
                                 "rejected")

    def test_syntax_error_is_repairable_without_verifying_unguarded_code(self):
        broken = HEADER + "{ let broken = ; }\n}\n"
        coder = QueueModel(["```rust\n" + PROOF_FN + "\n```"])
        task = {"input": ORIGINAL, "id": "synthetic__target", "suite": "VeruSAGE-Bench",
                "family": "synthetic"}
        session = Session(CONFIG, task, {"coder": coder}, FakeLibrary(),
                          self.directory / "syntax", Limits(), 42)
        node = session.evaluate(broken, State(ORIGINAL, "proof_failed", ""))
        self.assertEqual(node.status, "syntax_failed", node.feedback)
        self.assertTrue(node.expandable)
        self.assertEqual(session.verifier_calls, 0)
        repaired = session.propose(node, "Repair the parse error")
        self.assertEqual(repaired.status, "verified", repaired.feedback)
        self.assertEqual(session.verifier_calls, 1)

    def test_helper_extension_freezes_existing_functions(self):
        path = self.candidate(WITH_HELPER)
        args = [str(GUARD), "extend-helper", str(self.original), str(path), "godel_subgoal_0"]
        self.assertEqual(command(args)["returncode"], 0)
        path.write_text(FINAL)
        self.assertNotEqual(command(args)["returncode"], 0)

    def test_ast_freeze_rejects_mutation_and_commented_out_helper(self):
        base = self.directory / "helpers.rs"
        base.write_text(WITH_HELPER)
        for source in (
            FINAL.replace("by (nonlinear_arith)", "by {}"),
            FINAL.replace(HELPER, "/* " + HELPER + " */"),
        ):
            path = self.candidate(source)
            self.assertNotEqual(command([str(GUARD), "freeze-helpers", str(base), str(path)])["returncode"],
                                0)

    def test_real_hierarchical_search_verifies_helper_then_original_file(self):
        planner = QueueModel(["godel_subgoal_0: " + GOAL + "\nINTEGRATION: call helper"])
        coder = QueueModel(["```rust\n" + HELPER + "```", "```rust\n" + FINAL_FN + "\n```"])
        task = {"input": ORIGINAL, "id": "synthetic__target", "suite": "VeruSAGE-Bench",
                "family": "synthetic"}
        session = Session(CONFIG, task, {"planner": planner, "coder": coder}, FakeLibrary(),
                          self.directory / "hierarchy", Limits(repairs=0), 42)
        root = session.evaluate(ORIGINAL)
        self.assertEqual(root.status, "proof_failed", root.feedback)
        hierarchical(session, root)
        self.assertIsNotNone(session.solved, session.events)
        self.assertEqual(session.verifier_calls, 3)
        self.assertEqual([e["status"] for e in session.events if e["kind"] == "candidate"],
                         ["proof_failed", "helper_verified", "verified"])


if __name__ == "__main__":
    unittest.main()
