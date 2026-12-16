from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from verus_search.core import guard

ORIGINAL = "verus! {\nproof fn t(a: int, b: int)\n    ensures a == a,\n{\n}\n}\n"


class GuardMacroTests(unittest.TestCase):
    def check(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            before, after = Path(tmp) / "a.rs", Path(tmp) / "b.rs"
            before.write_text(ORIGINAL)
            after.write_text(ORIGINAL.replace("{\n}\n}", "{\n" + body + "\n}\n}"))
            accepted = {"returncode": 0, "stdout": "", "stderr": ""}
            with patch("verus_search.core.command", return_value=accepted) as structural:
                result = guard(before, after, "proof-guard", 10)
            return result, structural.called

    def test_inequality_and_negation_are_not_macros(self):
        for body in ("assert(a != b || a == b);", "if !(a == b) { assert(a != b); }",
                     "assert(!(a < b) || a < b);", "let n = a; assert(n != b ==> !(n == b));",
                     "return !(a == b);"):
            with self.subTest(body=body):
                result, structural = self.check(body)
                self.assertEqual(result["status"], "accepted")
                self.assertTrue(structural)  # the AST guard still runs on every candidate

    def test_new_macro_invocations_are_still_rejected(self):
        for body in ("admit!();", "my_macro!(a);", "assert_seqs_equal!(a, b);", "foo ! [a];",
                     "bar!{}", "a::b::c!(x);", "implies !(a == b);"):
            with self.subTest(body=body):
                result, structural = self.check(body)
                self.assertEqual(result["status"], "rejected")
                self.assertFalse(structural)

    def test_permitted_collection_literals_and_attributes_are_unchanged(self):
        self.assertEqual(self.check("let s = seq![1int]; assert(s.len() == 1);")[0]["status"],
                         "accepted")
        self.assertEqual(self.check("assert(forall|i: int| #[trigger] (i + 0) == i);")[0]["status"],
                         "accepted")
        self.assertEqual(self.check("#[verifier::spinoff_prover] let x = a;")[0]["status"],
                         "rejected")
        self.assertEqual(self.check("assume(false);")[0]["stderr"], "New trusted construct or bypass")
