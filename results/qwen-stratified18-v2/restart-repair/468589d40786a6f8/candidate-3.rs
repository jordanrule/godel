use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If all counts are zero, then the multiset is empty
        reveal(Multiset::empty());
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_properties, there exists some v such that count(v) > 0
            assert(m.len() > 0);
            assert(exists |v| 0 < m.count(v));
            // This contradicts the assumption that forall |v| m.count(v) == 0
            // So we must have m.len() == 0
        }
    }

    // Prove: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        // If the multiset is empty, then all counts are zero
        reveal(Multiset::empty());
        if m.len() == 0 {
            assert(m =~= Multiset::empty());
            assert forall|x| m.count(x) == 0 by {
                // The only multiset with length 0 is the empty multiset
                assert(m.count(x) == 0);
            }
        }
    }
}

}