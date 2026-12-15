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
            // This direction is actually vacuously true because if m.count(v) == 0 for all v,
            // then by lemma_multiset_empty_len, we know m.len() == 0, so the assumption
            // m.len() != 0 leads to contradiction.
            if m.count(v) == 0 {
                lemma_multiset_empty_len(m);
                assert(m =~= Multiset::<V>::empty());
                assert(m.len() == 0);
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
                assert(m.count(v) == 0);
            }
        }
    };
}

}
