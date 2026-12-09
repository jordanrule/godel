use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            assert(m.len() == 0) by {
                assert(m =~= Multiset::<V>::empty()) by {
                    assert forall |v| m.count(v) == 0 implies m =~= Multiset::<V>::empty() by {
                        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                    }
                    assert(m =~= Multiset::<V>::empty());
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        reveal(vstd::multiset::lemma_multiset_properties::<V>);
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::<V>::empty()) by {
                assert forall |v| 0 == m.count(v) implies m =~= Multiset::<V>::empty() by {
                    reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                }
                assert(m =~= Multiset::<V>::empty());
            }
        }
    };
}

}
