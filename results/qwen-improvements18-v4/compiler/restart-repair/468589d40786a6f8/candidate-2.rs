use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If all counts are zero, then the multiset is empty
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_empty_len, there exists some v such that count(v) > 0
            reveal(Multiset::empty::<V>());
            assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
            assert(m.len() != 0);
            assert(exists |v| 0 < m.count(v));
            // Contradiction with the assumption that all counts are zero
            assert(false);
        }
    }

    // Prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        // If the multiset is empty, then all counts must be zero
        if m.len() == 0 {
            reveal(Multiset::empty::<V>());
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0);
        }
    }
}

}