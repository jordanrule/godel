use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_properties,
            // there exists some value v such that 0 < m.count(v)
            let v = choose|v| 0 < m.count(v);
            assert(m.count(v) != 0);
        }
    }

    // Prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert(m.len() == 0 ==> forall|v| m.count(v) == 0) by {
        if m.len() == 0 {
            // If m.len() == 0, then by lemma_multiset_properties,
            // we have m =~= Multiset::empty(), so all counts are zero
            assert(forall|v| m.count(v) == 0);
        }
    }

    // Combine both directions
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}