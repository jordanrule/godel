use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // Case 1: m.len() == 0
        // If the multiset is empty, then by lemma_multiset_empty_len, 
        // we have that m.count(v) == 0 for all v.
        if m.len() == 0 {
            // The implication holds trivially
        } else {
            // Case 2: m.len() > 0
            // If m.len() > 0, then by lemma_multiset_empty_len, 
            // there exists some v such that m.count(v) > 0.
            // But we are assuming that m.count(v) == 0 for all v.
            // This is a contradiction, so this case cannot occur.
            // Therefore, m.len() must be 0.
            assert(m.len() > 0);
            reveal(m);
            assert(exists |x| m.count(x) > 0) by {
                // By lemma_multiset_empty_len, if m.len() > 0, then there exists x such that m.count(x) > 0
                assert(m.len() > 0 ==> exists |x| m.count(x) > 0);
                // Instantiate the trigger with a concrete witness
                let x = choose |x| m.count(x) > 0;
                assert(m.count(x) > 0);
            };
            // This case cannot happen because we assumed m.count(v) == 0 for all v
            // But we just proved there exists an x such that m.count(x) > 0
            // So we derive contradiction and conclude m.len() == 0
            assert(m.len() == 0);
        }
    };

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        // If m.len() == 0, then by lemma_multiset_empty_len,
        // we have that m is empty, so m.count(v) == 0 for all v.
        if m.len() == 0 {
            reveal(m);
            assert(m.count(v) == 0);
        }
    };
}

}