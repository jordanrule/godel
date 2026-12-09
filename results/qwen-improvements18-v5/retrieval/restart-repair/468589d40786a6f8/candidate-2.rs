use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove the forward direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If m.len() == 0, then by lemma_multiset_empty_len, m == Multiset::empty()
        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
        if m.len() == 0 {
            assert(m =~= Multiset::<V>::empty());
            assert(m.count(v) == 0);
        }
    }

    // Prove the backward direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert forall|m: Multiset<V>| (forall |v| m.count(v) == 0) implies m.len() == 0 by {
        // If for all v, m.count(v) == 0, then m is empty.
        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
        if forall |v| m.count(v) == 0 {
            assert(m =~= Multiset::<V>::empty());
            assert(m.len() == 0);
        }
    }

    // Now we can prove the biconditional directly:
    // Case 1: (forall v, m.count(v) == 0) => (m.len() == 0)
    // Case 2: (m.len() == 0) => (forall v, m.count(v) == 0)
    // Both are already proven above.
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}
