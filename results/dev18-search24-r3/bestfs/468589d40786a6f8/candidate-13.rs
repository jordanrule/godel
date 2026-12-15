use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert(
        forall |v| m.count(v) == 0 ==> m.len() == 0
    ) by {
        assert forall |v| m.count(v) == 0 implies m.len() != 0 by {
            if m.count(v) == 0 {
                assert(m.len() == 0) by {
                    lemma_multiset_empty_len(m);
                }
                assert(m.len() != 0 ==> false);
            }
        }
    };

    assert(
        m.len() == 0 ==> forall |v| m.count(v) == 0
    ) by {
        assert forall |v| m.len() == 0 implies m.count(v) == 0 by {
            if m.len() == 0 {
                lemma_multiset_empty_len(m);
                assert(m =~= Multiset::<V>::empty());
                assert forall |v| m.count(v) == 0 by {
                    // Since m is empty, by lemma_multiset_empty_len we know m =~= Multiset::<V>::empty()
                    // So for any v, m.count(v) must be 0.
                    assert(m.count(v) == 0);
                }
            }
        }
    };
}

}
