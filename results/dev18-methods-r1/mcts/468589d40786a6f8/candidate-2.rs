use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        // Forward direction: assume m.len() == 0, prove forall |v| m.count(v) == 0
        assert forall |v| m.count(v) == 0 by {
            if m.len() == 0 {
                reveal(Multiset::<V>::empty());
                assert(m =~= Multiset::empty()) by {
                    lemma_multiset_empty_len(m);
                }
                assert(m.count(v) == 0);
            }
        }

        // Backward direction: assume forall |v| m.count(v) == 0, prove m.len() == 0
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            if !(m.len() == 0) {
                lemma_multiset_empty_len(m);
                assert(exists |v: V| 0 < m.count(v));
                let v = choose |v: V| 0 < m.count(v);
                assert(m.count(v) > 0);
                assert(false);
            }
        }
    }
}

}
