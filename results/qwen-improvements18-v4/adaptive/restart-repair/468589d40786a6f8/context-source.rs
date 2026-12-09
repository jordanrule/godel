use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            // If for all v, count(v) == 0, then the multiset is empty
            // Use the lemma that states: m.len() == 0 <==> m =~= Multiset::empty()
            assert(m.len() == 0) by {
                reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                assert(m.len() == 0 <==> m =~= Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    // Since for all v, count(v) == 0, this means no elements are in the multiset
                    // So m is the empty multiset
                    assert(forall |v: V| m.count(v) == 0);
                    assert(m =~= Multiset::empty());
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m.len() == 0, then m is empty, so for all v, count(v) == 0
        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
        assert(m.len() == 0 <==> m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0) by {
            // By the lemma, if m is empty, then all counts are zero
            assert(m =~= Multiset::empty());
            assert forall |v| m.count(v) == 0 by {
                // For any element v, since m is empty, count(v) must be 0
                assert(m.count(v) == 0);
            }
        }
    };
}

}
