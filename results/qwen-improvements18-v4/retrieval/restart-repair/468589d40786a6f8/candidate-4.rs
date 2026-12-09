use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            assert(m.len() == 0) by {
                reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                assert(m.len() == 0 <==> m =~= Multiset::<V>::empty());
                assert(m =~= Multiset::<V>::empty()) by {
                    assert forall|x| m.count(x) == 0 implies m =~= Multiset::<V>::empty() by {
                        // This is a direct consequence of the lemma
                        assert(m.count(x) == 0 ==> m =~= Multiset::<V>::empty());
                    }
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
            reveal(vstd::multiset::lemma_multiset_properties::<V>);
            assert(m.len() == 0 ==> exists|x| 0 < m.count(x)) by {
                // Contradiction: if m.len() == 0, then there exists no element with count > 0
                assert(m.len() == 0 ==> !(exists|x| 0 < m.count(x)));
            }
            assert(m.len() == 0 ==> m.count(v) == 0) by {
                // If m is empty, then count of any element is 0
                assert(m.count(v) == 0) by {
                    assert(m =~= Multiset::<V>::empty());
                    assert(m.count(v) == 0) by {
                        // Using the property that empty multiset has count 0 for all elements
                        assert(m.count(v) == 0);
                    }
                }
            }
        }
    };
}

}
