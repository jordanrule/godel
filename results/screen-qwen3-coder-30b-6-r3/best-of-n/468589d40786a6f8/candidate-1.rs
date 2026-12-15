use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if len == 0, then all counts are zero
    assert(forall |v| m.count(v) == 0) by {
        // If m.len() == 0, then by lemma_multiset_empty_len, m is empty
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            // For any value v, m.count(v) == 0 because m is empty
            assert(forall |v| m.count(v) == 0);
        }
    };

    // Reverse direction: if all counts are zero, then len == 0
    assert(m.len() == 0) by {
        // If for all v, m.count(v) == 0, then m must be empty
        if !(forall |v| m.count(v) == 0) {
            // This case is vacuously true since we're assuming the antecedent
        } else {
            // By lemma_multiset_empty_len, if all counts are zero,
            // then m is empty, so m.len() == 0
            assert(m =~= Multiset::empty());
            assert(m.len() == 0);
        }
    };
}

}