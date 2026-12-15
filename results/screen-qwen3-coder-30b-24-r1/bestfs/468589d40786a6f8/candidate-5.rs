use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        len_is_zero_means_count_for_each_value_is_zero_forward(m);
    }

    assert(m.len() == 0 implies forall|v| m.count(v) == 0) by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(forall|v| m.count(v) == 0) by {
                assert(m =~= Multiset::empty()) by {
                    reveal(m);
                }
                assert(forall|v| m.count(v) == 0);
            }
        }
    }
}

proof fn len_is_zero_means_count_for_each_value_is_zero_forward<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    if m.len() != 0 {
        lemma_multiset_empty_len(m);
        assert(m.len() == 0) by {
            reveal(m);
            assert(m.len() > 0 ==> exists |v| 0 < m.count(v)) by {
                lemma_multiset_empty_len(m);
            }
            assert(false);
        }
    }
}

}