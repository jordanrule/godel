use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                reveal(m);
                assert(m.len() > 0) by {
                    // From lemma_multiset_empty_len: m.len() > 0 ==> exists v, 0 < m.count(v)
                    // So if m.len() > 0, then there exists some v such that m.count(v) > 0.
                    // But we assume forall v, m.count(v) == 0, contradiction.
                    // Hence, m.len() must be 0.
                    assert(m.len() > 0 ==> exists |v| 0 < m.count(v)) by {
                        // Using the lemma from vstd::multiset
                        lemma_multiset_empty_len(m);
                    }
                    // Contradiction
                    assert(false) by {
                        // If m.len() > 0, then exists v such that 0 < m.count(v)
                        // But we assumed forall v, m.count(v) == 0
                        let v = choose |v| 0 < m.count(v);
                        assert(m.count(v) > 0) by {
                            // This should follow from the existence of such v
                        }
                        assert(m.count(v) == 0) by {
                            // This is our assumption
                        }
                        assert(false);
                    }
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m.len() == 0, then by lemma_multiset_empty_len:
        // m.len() == 0 <==> m =~= Multiset::empty()
        // So every element has count 0.
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert forall |v| m.count(v) == 0 by {
            // Since m is empty, for any element v, count(v) = 0
            assert(m.count(v) == 0);
        }
    };
}

}
