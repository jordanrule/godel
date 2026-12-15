use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: assume m.len() == 0, prove forall |v| m.count(v) == 0
    assert forall|v| m.count(v) == 0 by {
        if m.len() == 0 {
            // If the multiset is empty, then by lemma_multiset_empty_len,
            // we know that m =~= Multiset::empty(), so all counts must be zero.
            reveal(Multiset::<V>::empty);
            assert(m =~= Multiset::<V>::empty());
            assert(m.count(v) == 0);
        }
    }

    // Reverse direction: assume forall |v| m.count(v) == 0, prove m.len() == 0
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // We will show that if all counts are zero, then m must be empty.
        // From lemma_multiset_empty_len, we know that m.len() == 0 iff m =~= Multiset::empty().
        // So we can prove this by showing that m is equal to the empty multiset.
        if m.len() > 0 {
            // If m has positive length, then by lemma_multiset_empty_len,
            // there must exist some element v such that m.count(v) > 0.
            // But we assumed all counts are zero, which leads to contradiction.
            assert(exists |v: V| 0 < m.count(v));
            choose|w: V| 0 < m.count(w);
            assert(0 < m.count(w));
            assert(false);
        }
    }

    // Now we can establish equivalence.
    // Both directions have been proven above.
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}