use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.len() > 0) by {
                reveal(lemma_multiset_empty_len::<V>);
                assert(m.len() > 0 ==> exists |v: V| 0 < m.count(v)) by {
                    assert(m.len() > 0 ==> exists |v: V| 0 < m.count(v));
                }
                assert(exists |v: V| 0 < m.count(v));
                assert(false); // contradiction
            }
        }
    }

    assert(m.len() == 0 implies forall |v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    }
}

}
