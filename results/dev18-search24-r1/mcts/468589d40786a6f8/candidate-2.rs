use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        decreases m.len();
        if m.len() != 0 {
            assert(m.len() > 0) by {
                reveal(multiset::lemma_multiset_empty_len::<V>);
            }
            assert(exists |v2| 0 < m.count(v2)) by {
                reveal(multiset::lemma_multiset_empty_len::<V>);
            }
            let v2 = choose |v2| 0 < m.count(v2);
            assert(m.count(v2) > 0);
            assert(false);
        }
    }

    assert(m.len() == 0 implies forall |v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(multiset::lemma_multiset_empty_len::<V>);
            assert(forall |v| m.count(v) == 0) by {
                assert forall |v| m.count(v) == 0 by {
                    assert(m.count(v) == 0) by {
                        reveal(multiset::lemma_multiset_empty_len::<V>);
                    }
                }
            }
        }
    }
}

}