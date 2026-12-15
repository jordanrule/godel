use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove left-to-right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // If m.len() != 0, then by multiset lemma, there exists some value v such that m.count(v) > 0
            assert(m.len() > 0) by {
                reveal(m);
                // Use lemma_multiset_empty_len to show contradiction if m.len() == 0
                if m.len() == 0 {
                    assert(m =~= Multiset::empty()) by {
                        reveal(m);
                        // This should hold by the lemma, but we're reasoning step by step
                        lemma_multiset_empty_len(m);
                    };
                    // But if m is empty, then all counts must be zero, which contradicts our assumption
                    // that there exists a value with count > 0
                    assert(false);
                }
            }
            // So m.len() > 0, and therefore there exists v such that m.count(v) > 0
            // This contradicts the premise that m.count(v) == 0 for all v
            assert(false);
        }
    }

    // Prove right-to-left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert(m.len() == 0) by {
        // We know that if m.len() == 0, then m is empty
        // And by definition, an empty multiset has count 0 for every element
        reveal(m);
        lemma_multiset_empty_len(m);
    };

    // Now we have both directions, so the biconditional holds
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}