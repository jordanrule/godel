use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        // Forward direction: assume m.len() == 0, prove forall |v| m.count(v) == 0
        assert forall |v| m.count(v) == 0 by {
            if m.len() == 0 {
                reveal(Multiset::<V>::empty());
                assert(m =~= Multiset::<V>::empty()) by {
                    lemma_multiset_empty_len(m);
                }
                assert(m.count(v) == 0) by {
                    // Since m is equal to empty multiset, all counts must be zero
                    assert(m.count(v) == Multiset::<V>::empty().count(v));
                    assert(Multiset::<V>::empty().count(v) == 0);
                }
            }
        }

        // Backward direction: assume forall |v| m.count(v) == 0, prove m.len() == 0
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            if !(m.len() == 0) {
                // Then m.len() > 0, so there exists some value v such that m.count(v) > 0
                lemma_multiset_empty_len(m);
                assert(m.len() > 0) by {
                    // This follows from the assumption that m is not empty
                }
                assert(exists |v: V| 0 < m.count(v)) by {
                    // From lemma_multiset_empty_len, if m.len() > 0 then there exists an element
                    // with positive count
                }
                // But we assumed that all counts are zero, contradiction!
                // Therefore, m must have length 0
                assert(false); // contradiction
            }
        }
    }
}

}
