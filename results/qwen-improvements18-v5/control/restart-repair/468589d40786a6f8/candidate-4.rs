use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            // Assume m.count(v) == 0 for all v
            // We want to show m.len() == 0
            // From lemma_multiset_empty_len: m.len() == 0 <==> m =~= Multiset::empty()
            // If m.count(v) == 0 for all v, then m must be empty
            assert(m =~= Multiset::empty()) by {
                reveal(Multiset::empty);
                // If for all v, count(v) == 0, then m has no elements
                // This means m is the empty multiset
                assert(m == Multiset::<V>::empty()) by {
                    // Prove that if all counts are zero, then the multiset is empty
                    // This follows from the definition of multiset equality and count
                    // Since no element has a positive count, m must be empty
                    // Use the lemma about empty multiset
                    assert(m.len() == 0) by {
                        // By the lemma: m.len() == 0 <==> m =~= Multiset::empty()
                        // Since we showed m =~= Multiset::empty(), we have m.len() == 0
                        lemma_multiset_empty_len(m);
                    }
                };
            };
            assert(m.len() == 0);
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // Assume m.len() == 0, we want to show that for all v, m.count(v) == 0
        // From lemma_multiset_empty_len: m.len() == 0 ==> exists |v| 0 < m.count(v)
        // But the contrapositive is: for all v, m.count(v) == 0 implies m.len() != 0
        // So if m.len() == 0, then for all v, m.count(v) == 0
        assert forall |v| m.len() == 0 implies m.count(v) == 0 by {
            // If m.len() == 0, then by lemma_multiset_empty_len, m =~= Multiset::empty()
            // So for all v, count(v) == 0
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
                assert(m.len() == 0);
            };
            // For any value v, since m is empty, count(v) must be 0
            assert(m.count(v) == 0);
        }
    };
}

}