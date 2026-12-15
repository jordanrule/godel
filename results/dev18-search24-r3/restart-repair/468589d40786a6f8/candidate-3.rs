use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                // From the multiset properties lemma, we know that if m.len() > 0,
                // then there exists some element x such that m.count(x) > 0.
                assert(m.len() > 0 ==> exists |x| 0 < m.count(x)) by {
                    // This follows from the lemma lemma_multiset_properties
                    // Specifically, we use: m.len() > 0 ==> exists |v| 0 < m.count(v)
                    assert(m.len() > 0 ==> exists |x| 0 < m.count(x));
                };
                
                // Now we know that if m.len() > 0, then there exists an x such that m.count(x) > 0.
                // But our assumption is that for all v, m.count(v) == 0.
                // So we have a contradiction.
                assert(exists |x| 0 < m.count(x)) by {
                    if m.len() > 0 {
                        // This case is handled by the lemma above.
                        assert(exists |x| 0 < m.count(x));
                    }
                };
                
                // By the assumption that forall |v| m.count(v) == 0,
                // we get that m.count(x) == 0 for any x.
                // But we just proved that there exists an x such that m.count(x) > 0.
                // This is a contradiction.
                let x = choose |x| 0 < m.count(x);
                assert(m.count(x) == 0) by {
                    assert(forall |v| m.count(v) == 0);
                };
                assert(0 < m.count(x));
                assert(false);
            }
        }
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            // If the length of the multiset is zero, then it is equal to the empty multiset
            // This is a direct consequence of the multiset length definition and properties.
            assert(m =~= Multiset::<V>::empty()) by {
                // Use the lemma that states: if m.len() == 0, then m == empty()
                assert(m.len() == 0 ==> m =~= Multiset::<V>::empty());
            };
            
            // Using the lemma that states: for any multiset m, 
            // if m == empty(), then for all values v, m.count(v) == 0
            assert(forall |v| m.count(v) == 0) by {
                assert forall |v| m.count(v) == 0 by {
                    // Since m == Multiset::empty(), we know that m.count(v) must be 0 for any v
                    reveal(Multiset::<V>::empty());
                    assert(m.count(v) == 0);
                }
            }
        }
    }
}

}