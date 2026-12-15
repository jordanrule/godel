use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // prove left-to-right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_empty_len,
            // there exists some value v such that m.count(v) > 0.
            // This contradicts the assumption that forall v, m.count(v) == 0.
            // Therefore, we must have m.len() == 0.
            let some_v = choose|v| 0 < m.count(v);
            assert(m.count(some_v) > 0);
            assert(m.len() > 0) by {
                reveal(Multiset::empty());
                assert(m.count(some_v) > 0 ==> m.len() > 0) by {
                    // Use lemma_insert_len to show that inserting an element increases length by 1
                    // So if count > 0, then len > 0
                    lemma_insert_len::<V>(Multiset::empty(), some_v);
                }
            }
        }
    }

    // prove right-to-left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert(m.len() == 0 ==> forall |v| m.count(v) == 0) by {
        if m.len() == 0 {
            // If m is empty, then it has no elements, so all counts are zero
            reveal(Multiset::empty());
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0) by {
                assert forall|v| m.count(v) == 0 by {
                    // Since m is empty, it's equal to Multiset::empty(),
                    // and by lemma_multiset_empty_len, we know that for any v,
                    // the count is 0.
                    lemma_multiset_empty_len::<V>(m);
                }
            }
        }
    }
}

}