use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove left-to-right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // If m.len() != 0, then there exists some value v such that m.count(v) > 0
            // This contradicts the assumption that for all v, m.count(v) == 0
            assert(m.len() > 0);
            assert(exists |v| 0 < m.count(v)) by {
                reveal(multiset::Multiset::len);
                assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
            }
            // Contradiction: we assumed forall v, m.count(v) == 0 but found some v where m.count(v) > 0
            assert(false);
        }
    }

    // Prove right-to-left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    if m.len() == 0 {
        assert(forall |v| m.count(v) == 0) by {
            // By lemma_multiset_empty_len, m.len() == 0 iff m is empty
            // So for any value v, m.count(v) must be 0
            reveal(multiset::Multiset::len);
            assert(m =~= multiset::Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    } else {
        // If m.len() != 0, we don't need to prove anything because the implication is vacuously true
        // But we still need to ensure the bidirectional implication holds.
        // The case when m.len() != 0 and forall v, m.count(v) == 0 is impossible,
        // so we just show the forward direction is true.
        assert(true);
    }
}

}