use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.count(v) > 0) by {
                reveal(lemma_multiset_empty_len);
                assert(m.len() > 0 ==> exists |x| 0 < m.count(x));
                let x = choose|y| 0 < m.count(y);
                assert(m.count(x) > 0);
            }
        }
    }

    assert(m.len() == 0 implies forall|v| m.count(v) == 0) by {
        if m.len() == 0 {
            reveal(lemma_multiset_empty_len);
            assert(m =~= Multiset::empty());
            assert(forall|v| m.count(v) == 0);
        }
    }

    assert((forall|v| m.count(v) == 0) == (m.len() == 0));
}

}