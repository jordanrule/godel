use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert(
        forall |v: V| m.count(v) == 0 == (m.len() == 0)
    ) by {
        // Forward direction: assume m.len() == 0, show forall v, m.count(v) == 0
        assert(m.len() == 0 ==> (forall |v| m.count(v) == 0)) by {
            if m.len() == 0 {
                reveal(Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    lemma_multiset_empty_len(m);
                }
                assert(forall |v| m.count(v) == 0) by {
                    assert(forall |v| m.count(v) == Multiset::empty().count(v)) by {
                        assert forall |v| m.count(v) == Multiset::empty().count(v) by {
                            // Since m =~= Multiset::empty(), their count functions are equal
                            assert(m.count(v) == Multiset::empty().count(v));
                        }
                    }
                    assert(forall |v| Multiset::empty().count(v) == 0) by {
                        assert forall |v| Multiset::empty().count(v) == 0 by {
                            // By definition of empty multiset, all counts are 0
                            assert(Multiset::empty().count(v) == 0);
                        }
                    }
                }
            }
        }

        // Reverse direction: assume forall v, m.count(v) == 0, show m.len() == 0
        assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
            if !(m.len() == 0) {
                // Then there exists some value v such that m.count(v) > 0
                lemma_multiset_empty_len(m);
                assert(m.len() > 0 ==> exists |v| 0 < m.count(v)) by {
                    // This is a direct consequence of lemma_multiset_empty_len
                    // which says m.len() > 0 iff there exists v with count(v) > 0
                }
                let v = choose |v| 0 < m.count(v);
                assert(0 < m.count(v));
                assert(m.count(v) != 0);
                assert(!(forall |v| m.count(v) == 0));
                // Contradiction with our assumption
                assert(false);
            }
        }
    }
}

}
