use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(m);
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0) by {
                assert(m.count(v) == 0) by {
                    // By the lemma about empty multiset
                    reveal(Multiset::empty);
                    assert(m.count(v) == Multiset::empty().count(v));
                    assert(Multiset::empty().count(v) == 0);
                }
            }
        }
    }

    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if forall |v| m.count(v) == 0 {
            // If all counts are zero, then the multiset must be empty
            reveal(m);
            assert(m.len() == 0) by {
                // Use lemma that says if all counts are zero, then length is zero
                assert(m.len() == 0) by {
                    // This follows from the definition of Multiset and its count function
                    // If count(v) == 0 for all v, then m must be empty
                    assert(m =~= Multiset::empty());
                    assert(m.len() == Multiset::empty().len());
                    assert(Multiset::empty().len() == 0);
                }
            }
        }
    }
}

}
