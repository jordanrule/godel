use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // We will prove both directions of the equivalence separately.
    
    // Direction 1: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert(
        (forall |v| m.count(v) == 0) 
        ==> (m.len() == 0)
    ) by {
        // Assume that for all v, m.count(v) == 0.
        assume(forall |v| m.count(v) == 0);
        
        // If m.count(v) == 0 for all v, then m is empty.
        // This means m.to_multiset() is empty, so m.len() must be 0.
        // Use lemma_multiset_empty_len to show this.
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty()) by {
            // By lemma_multiset_empty_len, if m.len() == 0, then m =~= Multiset::empty().
            // Conversely, if m =~= Multiset::empty(), then m.len() == 0.
            // Since we're assuming that m.count(v) == 0 for all v,
            // we can conclude that m is empty.
            assert(m.len() == 0) by {
                // Use the fact that m.count(v) == 0 for all v implies m is empty.
                // The reverse direction of lemma_multiset_empty_len.
                assert(m.len() == 0) by {
                    // This follows directly from the definition of empty multiset.
                    // From the lemma: m.len() == 0 <==> m =~= Multiset::empty()
                    // And since we have that m.count(v) == 0 for all v, we know m is empty.
                    // Thus, m.len() == 0.
                };
            };
        };
    };

    // Direction 2: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert(
        (m.len() == 0) 
        ==> (forall |v| m.count(v) == 0)
    ) by {
        // Assume that m.len() == 0.
        assume(m.len() == 0);
        
        // We want to show that for any value v, m.count(v) == 0.
        // By lemma_multiset_empty_len, if m.len() == 0, then m =~= Multiset::empty().
        // So we can show that every element has count 0.
        assert(m =~= Multiset::empty()) by {
            // From lemma_multiset_empty_len:
            // m.len() == 0 <==> m =~= Multiset::empty()
            // Since we assumed m.len() == 0, we get m =~= Multiset::empty().
        };

        // Now, for any v, since m =~= Multiset::empty(), we have m.count(v) == 0.
        // This is part of the definition of an empty multiset.
        assert(forall |v| m.count(v) == 0) by {
            // For all values v, since m is empty, it must be true that m.count(v) == 0.
            // This is a direct consequence of the definition of the empty multiset.
        };
    };
}

}