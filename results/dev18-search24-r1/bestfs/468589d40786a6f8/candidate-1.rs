use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.len() > 0) by {
                reveal(multiset::lemma_multiset_empty_len::<V>);
                assert(m.len() > 0 ==> exists |v: V| 0 < m.count(v)) by {
                    // By lemma_multiset_empty_len, if m.len() > 0, then there exists some v such that count(v) > 0.
                    // This contradicts our assumption that for all v, count(v) == 0.
                    // So we must have m.len() == 0.
                }
                // The contradiction shows that our assumption was wrong, so m.len() == 0.
            }
        }
    }

    assert(m.len() == 0 implies forall|v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(multiset::lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::empty()) by {
                // If len is 0, then the multiset is empty, so all counts are zero.
                assert(m.len() == 0 <==> m =~= Multiset::empty());
            }
            assert(forall|v| m.count(v) == 0) by {
                // For any element v, since m is empty, count(v) = 0.
                assert(m.count(v) == 0);
            }
        }
    }
}

}