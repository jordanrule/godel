use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            // If for all v, count(v) == 0, then the multiset is empty
            // From lemma_multiset_empty_len: m.len() == 0 <==> m =~= Multiset::empty()
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            assert(m.len() == 0) by {
                assert(m =~= Multiset::<V>::empty()) by {
                    // Since count(v) == 0 for all v, m is the empty multiset
                    assert forall |v| m.count(v) == 0 implies m =~= Multiset::<V>::empty() by {
                        // This follows from the lemma that states that if all counts are 0, then the multiset is empty
                        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                    }
                    // By extensionality, if m.count(v) == 0 for all v, then m == Multiset::empty()
                    assert(m =~= Multiset::<V>::empty());
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // From lemma_multiset_properties: m.len() > 0 ==> exists |v| 0 < m.count(v)
        // Contrapositive: for all v, m.count(v) == 0 implies m.len() == 0
        reveal(vstd::multiset::lemma_multiset_properties::<V>);
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            // If there exists no v such that count(v) > 0, then m must be empty
            // By lemma_multiset_empty_len, m.len() == 0
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::<V>::empty()) by {
                // If count(v) == 0 for all v, then m is empty
                assert forall |v| 0 == m.count(v) implies m =~= Multiset::<V>::empty() by {
                    reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                }
                assert(m =~= Multiset::<V>::empty());
            }
        }
    };
}

}
