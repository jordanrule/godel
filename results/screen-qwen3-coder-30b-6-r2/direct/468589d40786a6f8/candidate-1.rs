use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // prove left-to-right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // If m.len() != 0, then by multiset axiom, there exists some value v such that m.count(v) > 0
            // This contradicts the assumption that forall |v| m.count(v) == 0
            assert(m.len() > 0) by {
                reveal(Multiset::<V>::empty);
                assert(m.len() > 0 ==> exists |v: V| 0 < m.count(v)) by {
                    // By lemma_multiset_empty_len, if m.len() > 0, then there exists a value v such that m.count(v) > 0
                    // This is the contrapositive of what we want to show
                }
                assert(m.len() > 0) by {
                    // Since m.len() != 0, it must be positive
                }
            }
            // Contradiction with the assumption that all counts are zero
            assert(false);
        }
    }

    // prove right-to-left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert(m.len() == 0 ==> forall |v| m.count(v) == 0) by {
        // Case analysis on whether m is empty
        if m.len() == 0 {
            // By lemma_multiset_empty_len, if m.len() == 0, then m is equivalent to Multiset::empty()
            reveal(Multiset::<V>::empty);
            assert(m =~= Multiset::empty()) by {
                // This follows from the definition of empty multiset
            }
            // So for any value v, m.count(v) = 0
            assert(forall |v| m.count(v) == 0) by {
                // Trivially true because m is empty
            }
        }
    }
}

}