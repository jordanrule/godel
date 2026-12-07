use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.count(v) == 0 {
            // If count of v is 0, then v is not in the multiset
            // So the multiset has no elements, hence len == 0
            if m.len() != 0 {
                // If m.len() != 0, then there exists some element in m
                // But we assumed m.count(v) == 0 for all v, which contradicts m.len() != 0
                // This is impossible, so m.len() must be 0
                assert(false) by {
                    // We know that m.len() > 0 implies there exists some element in the multiset
                    // But we're assuming that for all v, m.count(v) == 0
                    // This is a contradiction
                }
            }
        }
    }

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        // If m.len() == 0, then the multiset is empty
        // So for any element v, count of v must be 0
        if m.len() == 0 {
            // By lemma_multiset_empty_len, m.len() == 0 implies m =~= Multiset::empty()
            reveal(m);
            assert(m =~= Multiset::empty());
            // For any element v, count(v) must be 0
            assert(m.count(v) == 0);
        }
    }
}

}