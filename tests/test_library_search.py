import unittest

from verus_search.library_search import candidates, parameters, split_types, unify


class LemmaSearchTests(unittest.TestCase):
    def test_nested_type_parameters_and_function_types(self):
        self.assertEqual(split_types("a: Map<K, Seq<V>>, f: spec_fn(K) -> V"),
                         ["a: Map<K, Seq<V>>", "f: spec_fn(K) -> V"])
        self.assertEqual(parameters("proof fn lemma<T>(s: Seq<T>, x: T) ensures true,"),
                         [("s", "Seq<T>"), ("x", "T")])

    def test_type_bindings_are_consistent(self):
        bound = unify("Seq<A>", "Seq<nat>", {})
        self.assertEqual(bound, {"A": "nat"})
        self.assertIsNone(unify("A", "int", bound))
        self.assertEqual(unify("Map<K,Seq<V>>", "Map<int,Seq<nat>>", {}),
                         {"K": "int", "V": "nat"})

    def test_method_application_preserves_the_original_signature(self):
        class Library:
            def retrieve(self, *args, **kwargs):
                return [{"signature": "proof fn lemma(self, x: A) ensures true,",
                         "scope": "::impl<< A >> for Seq < A >", "name": "lemma",
                         "module": "vstd::seq_lib"}]

        source = "verus! { pub proof fn p<A>(s: Seq<A>, x: A) ensures true, {} }\n"
        result = list(candidates(source, "VeruSAGE-Bench", Library()))
        self.assertTrue(result)
        self.assertIn("s.lemma(x);", result[0][0])
        self.assertIn("pub proof fn p<A>(s: Seq<A>, x: A) ensures true,", result[0][0])


if __name__ == "__main__":
    unittest.main()
