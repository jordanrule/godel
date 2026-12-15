import unittest
from pathlib import Path

from verus_search.focus import ast_context, target_chunk
from verus_search.templates import candidates, hint_sets

GUARD = "proof-guard/target/release/proof-guard"


class TemplateTests(unittest.TestCase):
    def test_only_empty_bodies_gain_relevant_hints(self):
        source = ("verus! { proof fn p(s: Seq<int>, t: Set<int>)\n"
                  "    ensures s.len() == s.len(),\n{\n}\n}\n")
        result = list(candidates(source, "p", 6))
        self.assertTrue(result)
        for text, hints in result:
            self.assertIn(f"broadcast use {hints[0]};", text)
            self.assertTrue(text.startswith("verus! { proof fn p(s: Seq<int>, t: Set<int>)"))
        full = "verus! { proof fn p(s: Seq<int>) ensures true, { assert(true); } }\n"
        self.assertEqual(list(candidates(full, "p", 6)), [])

    def test_limit_and_irrelevant_types(self):
        self.assertEqual(hint_sets("proof fn p(x: u64)", 4), [])
        self.assertEqual(len(hint_sets("Seq<int> Set<int> Map<int,int>", 3)), 3)

    @unittest.skipUnless(Path(GUARD).is_file(), "Build the pinned guard")
    def test_same_named_impl_methods_choose_the_chunk(self):
        source = ("verus! {\ntrait T { proof fn lemma(&self, o: &Self); }\n"
                  "impl T for u64 { #[verifier::external_body] proof fn lemma(&self, o: &Self) { unimplemented!() } }\n"
                  "impl T for usize { proof fn lemma(&self, o: &Self) { } }\n}\n")
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "x.rs"
            path.write_text(source)
            text = ast_context(path, "lemma", 32000, GUARD, 20,
                               chunk=target_chunk(source, "lemma"))
        self.assertIn("usize", text)


if __name__ == "__main__":
    unittest.main()
