use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            if m.len() != 0 {
                let v = choose |v| 0 < m.count(v);
                assert(m.count(v) > 0) by {
                    reveal lemma_multiset_empty_len(m);
                }
                assert(false);
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        assert forall |v| m.len() == 0 implies m.count(v) == 0 by {
            if m.len() == 0 {
                reveal lemma_multiset_empty_len(m);
                assert(m.count(v) == 0);
            }
        }
    };
}

}
