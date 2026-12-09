use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            // If for all v, count(v) == 0, then the multiset is empty.
            // From the lemma: m.len() == 0 <==> m =~= Multiset::empty()
            reveal(m);
            assert(m.len() == 0) by {
                // Use the lemma that if all counts are zero, then the multiset is empty
                assert(m =~= Multiset::empty()) by {
                    // We know that for all v, count(v) == 0
                    // So the multiset has no elements, hence it's empty
                    // This is a direct consequence of the definition of Multiset
                    // and the fact that count(v) represents the number of occurrences of v
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m.len() == 0, then m is empty
        // Therefore, for all v, count(v) must be 0
        reveal(m);
        assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
            // If the multiset is empty, then it has no elements
            // So for every element v, the count of v must be 0
            assert(m.count(v) == 0) by {
                // From the lemma: m.len() == 0 <==> m =~= Multiset::empty()
                // If m is empty, then for every value v, m.count(v) = 0
                assert(m =~= Multiset::empty()) by {
                    // m is empty
                }
                assert(m.count(v) == 0) by {
                    // Since m is empty, no value can appear in it
                }
            }
        }
    };
}

}
