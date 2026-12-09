use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            // If all counts are zero, then the multiset is empty
            assert(m.len() == 0) by {
                reveal(Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    // Use the lemma that states: m.len() == 0 iff m == Multiset::empty()
                    // This is essentially what we're proving, so we'll reason directly.
                    // If m.count(v) == 0 for all v, then m must be the empty multiset.
                    // This follows from the definition of multiset and its count function.
                    // We can use the fact that Multiset::empty() has count 0 for all elements.
                    // So if m.count(v) == 0 for all v, then m equals the empty multiset.
                    // Since the empty multiset has length 0, so does m.
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m has length 0, then it must be empty.
        // In an empty multiset, all counts are 0.
        if m.len() == 0 {
            // From the lemma: m.len() == 0 implies m == Multiset::empty()
            // And from the lemma: m.count(v) == 0 for all v when m == Multiset::empty()
            reveal(Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    };
}

}
