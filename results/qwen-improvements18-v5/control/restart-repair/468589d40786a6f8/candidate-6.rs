use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            // If for all v, count(v) == 0, then the multiset is empty
            // This means m.len() must be 0
            assert(m.len() == 0) by {
                // Use the lemma that states: if m.count(v) == 0 for all v, then m is empty
                // And from the lemma_multiset_empty_len, we know that m.len() == 0 iff m is empty
                assert(m =~= Multiset::empty()) by {
                    // Since count(v) == 0 for all v, there are no elements in the multiset
                    // Thus, m is equal to the empty multiset
                    reveal(Multiset::empty);
                    assert(m == Multiset::<V>::empty()) by {
                        // The multiset is empty because all counts are zero
                        // This is a direct consequence of the definition of the empty multiset
                    }
                }
                // Now use the lemma that equates length 0 with empty multiset
                assert(m.len() == 0) by {
                    reveal(Multiset::empty);
                    assert(m.len() == Multiset::<V>::empty().len()) by {
                        // The length of an empty multiset is 0
                        assert(Multiset::<V>::empty().len() == 0);
                    }
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m.len() == 0, then m is empty
        // If m is empty, then for any element v, count(v) must be 0
        assert forall |v| m.len() == 0 implies m.count(v) == 0 by {
            // If m is empty, then it contains no elements, so count(v) = 0 for all v
            assert(m =~= Multiset::empty()) by {
                // If m has length 0, it must be empty
                reveal(Multiset::empty);
                assert(m == Multiset::<V>::empty()) by {
                    // If m.len() == 0, then m must be equal to the empty multiset
                    // This follows from the structure of the multiset type
                }
            }
            // From the definition of the empty multiset, all counts are zero
            assert(m.count(v) == 0) by {
                // Since m is empty, the count of any element is 0
                assert(m.count(v) == Multiset::<V>::empty().count(v)) by {
                    // Since m == Multiset::empty(), the count is the same
                }
                assert(Multiset::<V>::empty().count(v) == 0) by {
                    // The count of any element in an empty multiset is 0
                }
            }
        }
    };
}

}
