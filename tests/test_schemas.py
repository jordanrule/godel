import unittest

from verus_search.schemas import candidate_schema, hierarchy_schema, plan_schema


class SchemaTests(unittest.TestCase):
    def test_planner_prior_uses_enumerated_supported_values_not_numeric_bounds(self):
        prior = plan_schema(3)["properties"]["actions"]["items"]["properties"]["prior"]
        self.assertEqual(prior["enum"], [.2, .4, .6, .8, 1])
        self.assertNotIn("minimum", prior)

    def test_edit_anchors_are_exact_unique_and_bounded(self):
        source = "line\nline\nproof fn target()\n{}\n"
        props = candidate_schema(source)["properties"]["edits"]["items"]["properties"]
        anchors = props["old"]["enum"]
        self.assertIn(source, anchors)
        self.assertIn("proof fn target()\n", anchors)
        self.assertNotIn("line\n", anchors)
        self.assertTrue(all(source.count(a) == 1 for a in anchors))
        self.assertEqual(candidate_schema(source)["properties"]["edits"]["maxItems"], 1)

    def test_hierarchy_uses_only_reserved_helper_names(self):
        schema = hierarchy_schema(2)
        names = schema["properties"]["helpers"]["items"]["properties"]["name"]["enum"]
        self.assertEqual(names, ["godel_subgoal_0", "godel_subgoal_1"])


if __name__ == "__main__":
    unittest.main()
