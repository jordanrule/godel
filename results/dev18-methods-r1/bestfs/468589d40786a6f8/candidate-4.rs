use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.len() > 0) by {
                reveal(Multiset::<V>::empty);
                assert(m.len() > 0 ==> exists |v| 0 < m.count(v)) by {
                    lemma_multiset_empty_len(m);
                }
                assert(exists |v| 0 < m.count(v));
            }
            assert(false);
        }
    }
    decreases m.len();

    assert(m.len() == 0 implies forall |v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(Multiset::<V>::empty);
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            }
            assert(forall |v| m.count(v) == 0) by {
                assert forall|v| m.count(v) == 0 by {
                    // Since m is empty, it has no elements, so all counts must be zero.
                }
            }
        }
    }
}

}
