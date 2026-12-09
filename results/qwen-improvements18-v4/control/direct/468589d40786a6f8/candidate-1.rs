use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(exists |x| m.count(x) > 0) by {
                reveal(Multiset::empty);
                assert(m.len() > 0 ==> exists |x| m.count(x) > 0) by {
                    // Use the lemma that if multiset length > 0, then there exists an element with count > 0
                    lemma_multiset_empty_len(m);
                }
            }
            assert(false); // contradiction
        }
    }

    assert forall|m| m.len() == 0 implies forall |v| m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            assert forall |v| m.count(v) == 0 by {
                // If the multiset is empty, then the count of any element is 0
                lemma_multiset_empty_len(m);
            }
        }
    }
}

}