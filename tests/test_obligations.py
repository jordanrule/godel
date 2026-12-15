import unittest

from verus_search.obligations import classify


def task(source, name="t"):
    return {"id": f"VeruSAGE-Bench/XX__{name}", "family": "Anvil",
            "input": "verus! {\n" + source + "\n}"}


class ObligationTests(unittest.TestCase):
    def kind(self, source, name="t"):
        return classify(task(source, name))["obligation_type"]

    def test_rules_follow_signature_and_contract_order(self):
        self.assertEqual(self.kind(
            "proof fn t(spec: TempPred<S>)\n requires spec.entails(lift_state(c.init())),\n"
            " ensures spec.entails(always(lift_state(inv()))),\n{\n}"), "invariant preservation")
        self.assertEqual(self.kind(
            "proof fn t(s: TempPred<S>, p: TempPred<S>)\n ensures s.entails(p.leads_to(p)),\n{\n}"),
            "temporal/liveness")
        self.assertEqual(self.kind("pub fn t(v: &Vec<u8>) -> (r: bool)\n ensures r,\n{\n true\n}"),
                         "invariant preservation")
        self.assertEqual(self.kind("proof fn t(a: &M, b: &M)\n requires a.ghost_serialize() == "
                                   "b.ghost_serialize(),\n ensures a == b,\n{\n}"), "marshalling")
        self.assertEqual(self.kind("proof fn t(s: Set<nat>)\n ensures s.len() >= 0,\n{\n}"),
                         "collection lemma")
        self.assertEqual(self.kind("proof fn t(i: int, n: nat)\n requires n > 0,\n"
                                   " ensures (i + n) % n == i % n,\n{\n}"), "arithmetic")

    def test_body_text_does_not_affect_the_label(self):
        self.assertEqual(self.kind("proof fn t(i: int)\n ensures i == i,\n{\n let s: Seq<int> = "
                                   "seq![]; assert(always(p));\n}"), "arithmetic")
