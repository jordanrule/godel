use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // Forward direction: if all counts are zero, then length is zero
        reveal(m);
        if m.len() != 0 {
            assert(m.len() > 0);
            assert(exists |v| 0 < m.count(v)) by {
                // This follows from lemma_multiset_empty_len
                lemma_multiset_empty_len(m);
            }
            // This leads to contradiction since we assumed all counts are 0
            assert(false);
        }
    }
    decreases m.len();

    assert(m.len() == 0 implies forall |v| m.count(v) == 0) by {
        // Backward direction: if length is zero, all counts must be zero
        // We can use lemma_multiset_empty_len to show this
        lemma_multiset_empty_len(m);
        if m.len() == 0 {
            assert(forall |v| m.count(v) == 0) by {
                // By the lemma, if len is 0, then the multiset is empty
                // So all elements have count 0
                assert(m =~= Multiset::empty());
                assert forall |v| m.count(v) == 0 by {
                    assert(m.count(v) == 0);
                }
            }
        }
    }
}

}
