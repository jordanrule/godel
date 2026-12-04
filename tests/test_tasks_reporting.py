from dataclasses import asdict
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree

from verus_search.core import digest, file_digest, read_jsonl, save_json, write_jsonl
from verus_search.engine import Limits
from verus_search.inference import InferenceError
from verus_search.reporting import report
from verus_search.runner import run
from verus_search.tasks import BENCHMARK_COMMIT, load_selection, select, validate_tasks
from test_strategies import FakeLibrary, QueueModel


def task(index, category="AL"):
    family = {"AL": "Anvil", "AC": "Anvil", "IR": "IronKV", "NO": "NodeReplication"}[category]
    source = f"verus! {{\nproof fn tgt()\n    ensures true,\n{{\n}}\n}} // {category} {index}"
    return {"id": f"VeruSAGE-Bench/{category}__{index}", "suite": "VeruSAGE-Bench",
            "category": category, "family": family, "group": family, "input": source,
            "input_sha256": digest(source), "split": "development", "exposed": True}


def selection(directory, tasks):
    directory.mkdir()
    write_jsonl(directory / "tasks.jsonl", tasks)
    selected = {f: sum(t["family"] == f for t in tasks) for f in {t["family"] for t in tasks}}
    save_json(directory / "manifest.json", {
        "tasks_sha256": file_digest(directory / "tasks.jsonl"),
        "selected": selected, "available": selected, "seed": 42,
    })


class SelectionTests(unittest.TestCase):
    def test_select_reads_only_inputs_and_groups_anvil(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tasks").mkdir()
            for category in ("AL", "AC", "IR", "NO", "OS"):
                for index in range(3):
                    (root / "tasks" / f"{category}__{index}.rs").write_text(f"{category} input {index}")
            (root / "tasks.jsonl").write_text("MUST NOT LOAD ANSWERS")
            commands = [
                {"returncode": 0, "stdout": BENCHMARK_COMMIT},
                {"returncode": 0, "stdout": ""},
            ]
            with patch("verus_search.tasks.command", side_effect=commands * 2):
                select(root, root / "a", 42, 2)
                select(root, root / "b", 42, 2)
            rows, meta = load_selection(root / "a")
            self.assertEqual(len(rows), 6)
            self.assertEqual(meta["available"], {"Anvil": 6, "IronKV": 3, "NodeReplication": 3})
            self.assertEqual(rows, read_jsonl(root / "b" / "tasks.jsonl"))
            self.assertEqual({r["group"] for r in rows}, {"Anvil", "IronKV", "NodeReplication"})
            self.assertTrue(all(r["exposed"] and r["split"] == "development" for r in rows))
            self.assertFalse(any("output" in r or "ground_truth" in r for r in rows))
            with self.assertRaises(FileExistsError):
                select(root, root / "a")

    def test_rejects_bad_hash_answers_unsupported_domains_and_false_holdout(self):
        row = task(0)
        for bad in (dict(row, output="answer"), dict(row, input="changed"),
                    dict(row, split="test"), dict(row, category="ST"), dict(row, exposed=False)):
            with self.assertRaises(ValueError):
                validate_tasks([bad])
        with self.assertRaises(ValueError):
            validate_tasks([row, row])

    def test_manifest_tampering_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "selection"
            selection(directory, [task(0)])
            (directory / "tasks.jsonl").write_text("{}\n")
            with self.assertRaisesRegex(ValueError, "changed"):
                load_selection(directory)

    def test_wrong_benchmark_revision_or_dirty_inputs_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            with patch("verus_search.tasks.command", return_value={"returncode": 0, "stdout": "wrong"}):
                with self.assertRaisesRegex(ValueError, "commit"):
                    select(tmp, Path(tmp) / "out")
            with patch("verus_search.tasks.command", side_effect=[
                {"returncode": 0, "stdout": BENCHMARK_COMMIT},
                {"returncode": 0, "stdout": " M tasks/AL__1.rs"},
            ]):
                with self.assertRaisesRegex(ValueError, "dirty"):
                    select(tmp, Path(tmp) / "out")


class ReportingTests(unittest.TestCase):
    def fixture(self, path, status="completed", solved=False):
        path.mkdir()
        tasks = [task(0), task(1, "IR")]
        write_jsonl(path / "tasks.jsonl", tasks)
        meta = {
            "status": status, "methods": ["bestfs"], "seed": 42, "limits": asdict(Limits()),
            "config": {"request_timeout": 10, "verify_timeout": 10},
            "selection": {"tasks_sha256": file_digest(path / "tasks.jsonl"),
                          "selected": {"Anvil": 1, "IronKV": 1},
                          "available": {"Anvil": 167, "IronKV": 118}},
            "verifiers": {"pin": "same"}, "guard_sha256": "same",
            "application_sha256": {"app": "same"}, "library": {"same": "index"}, "models": {},
        }
        save_json(path / "provenance.json", meta)
        write_jsonl(path / "results.jsonl", [
            {"id": t["id"], "family": t["family"], "method": "bestfs", "solved": solved and i == 0,
             "status": "solved" if solved and i == 0 else "context_limit",
             "calls": 1, "output_tokens": 7, "verifier_calls": 1, "seconds": .01,
             "roles": {"planner": {"calls": 1, "completion_tokens": 7, "prompt_tokens": 13,
                                   "reserved_tokens": 0}},
             "candidate_statuses": {"proof_failed": 1}}
            for i, t in enumerate(tasks)
        ])
        return meta

    def test_report_keeps_failures_in_denominator_and_emits_valid_svg(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root / "run", solved=True)
            report([root / "run"], root / "report")
            value = json.loads((root / "report" / "comparison.json").read_text())
            summary = value["summary"][0]
            self.assertEqual(summary["selected"], 2)
            self.assertEqual(summary["solved_percent"], 50)
            self.assertEqual(summary["roles"]["planner"]["completion_tokens"], 14)
            self.assertEqual(summary["candidate_statuses"]["proof_failed"], 2)
            self.assertIn("1/118 selected", (root / "report" / "report.md").read_text())
            for name in ("solved_percent", "calls", "output_tokens", "verifier_calls", "seconds",
                         "solve-calls", "search-work"):
                ElementTree.parse(root / "report" / f"{name}.svg")
            self.assertIn("planner_prompt_tokens", (root / "report" / "comparison.csv").read_text())
            with self.assertRaises(FileExistsError):
                report([root / "run"], root / "report")

    def test_report_rejects_incomplete_mismatched_or_tampered_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root / "incomplete", status="running")
            with self.assertRaisesRegex(ValueError, "incomplete"):
                report([root / "incomplete"], root / "out")
            self.fixture(root / "a")
            meta = self.fixture(root / "b")
            meta["limits"]["calls"] += 1
            save_json(root / "b" / "provenance.json", meta)
            with self.assertRaisesRegex(ValueError, "budgets"):
                report([root / "a", root / "b"], root / "out")
            rows = read_jsonl(root / "a" / "results.jsonl")
            write_jsonl(root / "a" / "results.jsonl", rows[:1])
            with self.assertRaisesRegex(ValueError, "per-task"):
                report([root / "a"], root / "out")


class RunnerTests(unittest.TestCase):
    def test_complete_fake_model_run_persists_evidence_and_auto_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tasks = [task(0)]
            selection(root / "selection", tasks)
            planner = QueueModel(["1.0 | prove"])
            coder = QueueModel(["```rust\nverus! { proof fn tgt() { assert(true); } }\n```"])
            library = FakeLibrary()
            library.meta = {"fixture": True}
            config = {"limits": asdict(Limits()), "seed": 42, "request_timeout": 10,
                      "verify_timeout": 10, "guard": "guard", "library": "index",
                      "verifiers": {"VeruSAGE-Bench": {"args": []}}}
            environment = {"verifiers": {}, "guard_sha256": "", "application_sha256": {}}
            with patch("verus_search.runner.provenance", return_value=environment), \
                 patch("verus_search.runner.Library", return_value=library), \
                 patch("verus_search.runner.load_models", return_value=(
                     {"planner": planner, "coder": coder}, {})), \
                 patch("verus_search.engine.guard", return_value={"status": "accepted"}), \
                 patch("verus_search.engine.verify", side_effect=[
                     {"status": "failed", "stdout": "failure", "stderr": "", "errors": 1},
                     {"status": "verified", "stdout": "success", "stderr": "", "errors": 0},
                 ]):
                run(config, root / "selection", root / "run", ["best-of-n"])
            meta = json.loads((root / "run" / "provenance.json").read_text())
            self.assertEqual(meta["status"], "completed")
            result = read_jsonl(root / "run" / "results.jsonl")[0]
            self.assertTrue(result["solved"])
            self.assertEqual(result["verifier_calls"], 2)
            self.assertEqual(result["calls"], 2)
            self.assertTrue((root / "run" / "report" / "report.md").is_file())
            traces = list((root / "run" / "report" / "traces").rglob("*.svg"))
            self.assertEqual(len(traces), 1)
            ElementTree.parse(traces[0])
            self.assertIn("verified", traces[0].read_text())
            self.assertEqual(len(list((root / "run").rglob("proof.rs"))), 1)

    def test_scoped_verification_args_cannot_masquerade_as_full_file_run(self):
        config = {"limits": asdict(Limits()), "seed": 42, "request_timeout": 10, "verify_timeout": 10,
                  "verifiers": {"VeruSAGE-Bench": {"args": ["--verify-function", "easy"]}}}
        with self.assertRaisesRegex(ValueError, "unrestricted"):
            run(config, "unused", "unused", ["bestfs"])


if __name__ == "__main__":
    unittest.main()
