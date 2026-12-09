use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            reveal_multiset(m);
            assert(m.len() > 0) by {
                lemma_multiset_empty_len(m);
            }
            assert(exists |v| 0 < m.count(v)) by {
                lemma_multiset_empty_len(m);
            }
            let v0 = choose |v| 0 < m.count(v);
            assert(m.count(v0) > 0);
            assert(m.count(v0) != 0);
        }
    }
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            reveal_multiset(m);
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            }
            assert(m.count(v) == 0) by {
                assert(m =~= Multiset::empty());
                assert(Multiset::empty().count(v) == 0);
            }
        }
    }
}

}