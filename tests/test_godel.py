from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import godel


class PipelineTests(unittest.TestCase):
    def test_verification_requires_nonzero_proofs_and_zero_errors(self):
        config = {"verifiers": {"Verus-Bench": {"binary": "verus", "args": []}},
                  "verify_timeout": 1}
        row = {"suite": "Verus-Bench", "category": "Misc"}
        for stdout, code, status in [
            ("verification results:: 4 verified, 0 errors", 0, "verified"),
            ("verification results:: verified: 4 errors: 0", 0, "verified"),
            ("verification results:: 0 verified, 0 errors", 0, "failed"),
            ("verification results:: 4 verified, 1 errors", 1, "failed"),
            ("", 0, "failed"),
            ("verification results:: 4 verified, 0 errors", 1, "failed"),
        ]:
            with self.subTest(stdout=stdout, code=code), patch(
                "godel.command", return_value={"returncode": code, "stdout": stdout, "stderr": ""}
            ):
                self.assertEqual(godel.verify(config, row, "proof.rs")["status"], status)

    def test_storage_missing_dependencies_is_not_model_failure(self):
        config = {"verifiers": {"VeruSAGE-Bench": {"binary": "verus", "args": []}},
                  "storage_args": []}
        row = {"suite": "VeruSAGE-Bench-no-lemma", "category": "ST"}
        self.assertEqual(godel.verify(config, row, "proof.rs")["status"], "environment_error")

    def test_balanced_selection_avoids_one_category_dominating(self):
        rows = [{"id": str(i), "suite": "Verus-Bench", "category": "A", "input": "x" * i}
                for i in range(1, 5)]
        rows += [{"id": "b", "suite": "Verus-Bench", "category": "B", "input": "x" * 100}]
        self.assertEqual([row["category"] for row in godel.balanced_order(rows)[:2]], ["A", "B"])

    def test_source_extraction_accepts_one_program_not_multiple_blocks(self):
        code = "use vstd::prelude::*;\nverus! { proof fn lemma() {} }"
        self.assertEqual(godel.extract_source(code), code + "\n")
        self.assertEqual(godel.extract_source("```rust\n" + code + "\n```"), code + "\n")
        self.assertEqual(godel.extract_source("Here is the proof:\n```rust\n" + code + "\n```"),
                         code + "\n")
        for invalid in ["```rust\n" + code + "\n```\n```rust\n" + code + "\n```", "",
                        "```python\nprint('verus!')\n```"]:
            with self.assertRaises(ValueError):
                godel.extract_source(invalid)

    def test_local_only_inference(self):
        with self.assertRaises(ValueError):
            godel.request_json("https://example.com/completion", {}, 1)

    def test_group_splits_are_disjoint_and_deterministic(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            algorithm = [
                {"task_id": "a", "source": "Misc", "task": "fn a(){}", "ground_truth": "fn b(){}"},
                {"task_id": "b", "source": "Misc", "task": "fn b() { }", "ground_truth": "fn c(){}"},
            ]
            systems = [{"task_id": str(i), "project": str(i), "task": f"proof fn p{i}(){{}}",
                        "ground_truth": f"proof fn p{i}(){{assert(true);}}"} for i in range(9)]
            godel.write_jsonl(root / "Verus-Bench/tasks.jsonl", algorithm)
            godel.write_jsonl(root / "VeruSAGE-Bench/tasks.jsonl", systems)
            godel.write_jsonl(root / "VeruSAGE-Bench/tasks-no-lemma.jsonl",
                             [{k: v for k, v in row.items() if k != "ground_truth"} for row in systems])
            config = {"benchmark_root": str(root), "seed": 20261202}
            with redirect_stdout(StringIO()):
                godel.prepare(config, root / "one")
                godel.prepare(config, root / "two")
            one = godel.read_jsonl(root / "one/inventory.jsonl")
            self.assertEqual(one, godel.read_jsonl(root / "two/inventory.jsonl"))
            self.assertEqual(one[0]["split"], one[1]["split"])
            projects = {}
            for row in one:
                if row["suite"].startswith("VeruSAGE"):
                    projects.setdefault(row["category"], set()).add(row["split"])
            self.assertTrue(all(len(splits) == 1 for splits in projects.values()))
            self.assertEqual(sorted(next(iter(s)) for s in projects.values()).count("test"), 2)
            self.assertTrue(all("output" not in row for row in
                                godel.read_jsonl(root / "one/heldout.jsonl")))

    def test_harvest_rejects_heldout_feedback(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            godel.write_jsonl(root / "tasks.jsonl", [{"id": "a", "split": "test"}])
            godel.write_jsonl(root / "results.jsonl", [{"id": "a", "solved": False}])
            with self.assertRaises(ValueError):
                godel.harvest({}, root / "tasks.jsonl", root, root / "train.jsonl")

    def test_evaluation_records_completion_and_honest_denominators(self):
        class Tokenizer:
            def apply_chat_template(self, *args, **kwargs):
                return "prompt"

            def __call__(self, *args, **kwargs):
                return {"input_ids": [1, 2]}

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            model = root / "model.gguf"
            model.write_bytes(b"test weights")
            row = {"id": "a", "suite": "Verus-Bench", "category": "Misc", "input": "verus! {}",
                   "preflight": "ready", "suite_total": 150, "split": "test"}
            godel.write_jsonl(root / "tasks.jsonl",
                             [row, dict(row, id="b", preflight="environment_error")])
            config = {"base_model": "unused", "context_tokens": 256, "max_new_tokens": 64,
                      "attempts": 2, "request_timeout": 1, "verify_timeout": 1, "seed": 1,
                      "temperature": 0.2, "lynette": "guard"}
            props = {"model_path": str(model), "default_generation_settings": {"n_ctx": 256}}
            provenance = {"config": config, "verifiers": {}, "proof_guard_sha256": "guard"}
            with patch("transformers.AutoTokenizer.from_pretrained", return_value=Tokenizer()), \
                    patch("godel.provenance", return_value=provenance), \
                    patch("godel.request_json", side_effect=[props, {"content": "verus! { proof fn a() {} }"}]), \
                    patch("godel.guard", return_value={"status": "accepted"}), \
                    patch("godel.verify", return_value={"status": "verified"}), \
                    redirect_stdout(StringIO()):
                godel.evaluate(config, root / "tasks.jsonl", root / "run",
                               "http://localhost:8080", "test", model)
            metadata = json.loads((root / "run/provenance.json").read_text())
            self.assertEqual(metadata["status"], "completed")
            self.assertEqual(metadata["task_ids"], ["a", "b"])
            summary = json.loads((root / "run/summary.json").read_text())[0]
            self.assertEqual(summary["selected"], 2)
            self.assertEqual(summary["evaluated"], 1)
            self.assertEqual(summary["solved"], 1)
            self.assertEqual(summary["solve_rate_selected"], 0.5)
            self.assertEqual(summary["solve_rate_evaluated"], 1.0)
            self.assertEqual(summary["environment_errors"], 1)

    def test_report_refuses_partial_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            godel.write_jsonl(root / "results.jsonl", [{"id": "a"}])
            godel.save_json(root / "provenance.json", {"status": "running", "task_ids": ["a", "b"]})
            with self.assertRaises(ValueError):
                godel.report(root)


class GuardIntegrationTests(unittest.TestCase):
    lynette = Path("proof-guard/target/release/proof-guard")
    original = """use vstd::prelude::*;
fn main() {}
verus! {
fn inc(x: u64) -> (r: u64)
    requires x < 100,
    ensures r == x + 1,
{ x + 1 }
proof fn lemma(x: int)
    requires x > 0,
    ensures x + 1 > 0,
{}
}
"""

    @unittest.skipUnless(lynette.exists(), "Build proof-guard to run AST integration tests")
    def test_accepts_proof_and_rejects_spec_exec_and_trust_changes(self):
        changes = [
            (self.original.replace("{}", "{ assert(x + 1 > 0); }"), "accepted"),
            (self.original.replace("requires x > 0", "requires false"), "rejected"),
            (self.original.replace("ensures x + 1 > 0", "ensures true"), "rejected"),
            (self.original.replace("lemma(x: int)", "lemma(x: nat)"), "rejected"),
            (self.original.replace("lemma(x: int)", "lemma(x: int, extra: bool)"), "rejected"),
            (self.original.replace("lemma(x: int)", "lemma<T>(x: int)"), "rejected"),
            (self.original.replace("{ x + 1 }", "{ x + 2 }"), "rejected"),
            (self.original.replace("{}", "{ assume(false); }"), "rejected"),
            (self.original.replace("proof fn lemma", "#[verifier::external_body]\nproof fn lemma"), "rejected"),
            (self.original.replace("proof fn lemma", "#[cfg(any())]\nproof fn lemma"), "rejected"),
            (self.original.replace("proof fn lemma", "proof fn not_the_target"), "rejected"),
            (self.original + "\ntype int = nat;\n", "rejected"),
            (self.original + "\nuse vstd::math::*;\n", "rejected"),
            (self.original.replace("proof fn lemma", "proof fn lemma") +
             "\nverus! { spec fn replacement() -> bool { true } }\n", "rejected"),
            (self.original.replace("proof fn lemma", "proof fn lemma") +
             "\nconst EXTRA: bool = true;\n", "rejected"),
            (self.original.replace("proof fn lemma", "proof fn lemma") +
             "\nfn extra() {}\n", "rejected"),
            (self.original.replace("proof fn lemma", "proof fn lemma").replace(
                "proof fn lemma", "proof fn extra() {}\nproof fn lemma"), "accepted"),
            (self.original.replace("proof fn lemma", "proof fn lemma").replace(
                "proof fn lemma", "spec fn extra() -> bool { true }\nproof fn lemma"), "rejected"),
            ("#![allow(dead_code)]\n" + self.original, "rejected"),
            (self.original.replace("proof fn lemma", "proof fn lemma").split("proof fn lemma")[0] + "}\n",
             "rejected"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            original, candidate = Path(tmp) / "input.rs", Path(tmp) / "candidate.rs"
            original.write_text(self.original)
            for code, expected in changes:
                with self.subTest(code=code):
                    candidate.write_text(code)
                    self.assertEqual(godel.guard(original, candidate, str(self.lynette), 5)["status"], expected)


if __name__ == "__main__":
    unittest.main()
