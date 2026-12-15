use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                assert(m.count(v) > 0) by {
                    // Use the lemma that states: if multiset length > 0, then there exists some element with count > 0
                    assert(m.len() > 0 ==> exists |x| 0 < m.count(x)) by {
                        // This follows from the definition of multiset length being positive
                        // We can't directly reveal empty(), but we can use the fact that if m.len() > 0,
                        // then m must not be empty, so there must be at least one element with positive count.
                        // The following assertion is valid by the definition of multiset length and count.
                        if m.len() > 0 {
                            assert(exists |x| 0 < m.count(x)) by {
                                // Since m.len() > 0, there exists at least one value x such that m.count(x) > 0
                                // This is an internal property of the multiset structure.
                                // Here we use the fact that m is not empty when its length is greater than zero.
                                // We don't need to reveal the implementation of empty().
                                // Instead, rely on the logical properties of multiset counts.
                                let x = choose |x| 0 < m.count(x); // This will work if the precondition holds
                                assert(0 < m.count(x));
                            }
                        }
                    }
                    // Now we know that if m.len() > 0, then there exists x such that m.count(x) > 0.
                    // Therefore, if we're assuming m.count(v) == 0 for all v, and also m.len() != 0,
                    // we have a contradiction.
                    assert(false);
                }
            }
        }
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            // If the length of the multiset is zero, then it is equal to the empty multiset
            // This is a direct consequence of the multiset length definition
            assert(m =~= Multiset::<V>::empty());
            
            // Using the lemma that states: for any multiset m, 
            // if m == empty(), then for all values v, m.count(v) == 0
            assert(forall |v| m.count(v) == 0) by {
                assert forall |v| m.count(v) == 0 by {
                    // Since m == Multiset::empty(), we know that m.count(v) must be 0 for any v
                    assert(m.count(v) == 0);
                }
            }
        }
    }
}

}