use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_implies_right = |m: Multiset<V>| {
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0);
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0);
    };
    assert forall|m: Multiset<V>| m.len() == 0 implies forall |v| m.count(v) == 0 by {
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0);
    };
    assert forall|m: Multiset<V>| forall |v| m.count(v) == 0 implies m.len() == 0 by {
        lemma_multiset_empty_len(m);
        if m.len() != 0 {
            assert(exists |v| 0 < m.count(v));
            let v = choose |v| 0 < m.count(v);
            assert(m.count(v) > 0);
        }
    };
}

}