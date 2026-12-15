use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

proof fn helper_empty_multiset<V>(m: Multiset<V>)
    ensures
        m.len() == 0 <==> m =~= Multiset::<V>::empty(),
        m.len() > 0 ==> exists |w| 0 < m.count(w),
{
    reveal(lemma_multiset_empty_len);
}

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            assert(m.count(v) == 0) by {
                helper_empty_multiset(m);
                assert(m.len() > 0 ==> exists |w| 0 < m.count(w));
                assert(m.len() != 0);
                assert(exists |w| 0 < m.count(w));
                let w = choose |w| 0 < m.count(w);
                assert(m.count(w) > 0);
                assert(m.count(v) == 0);
            }
        }
    }

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            helper_empty_multiset(m);
            assert(m =~= Multiset::empty());
            assert(m.count(v) == 0);
        }
    }
}

}