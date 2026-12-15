use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{

    assert(m.len() == 0 ==> (forall|v: V| m.count(v) == 0)) by {
        lemma_multiset_empty_len(m);
        assert forall|v: V| m.count(v) == 0 by {
            assert(m =~= Multiset::empty());
            assert(m.count(v) == Multiset::empty().count(v));
        }
    }
    assert((forall|v: V| m.count(v) == 0) ==> m.len() == 0) by {
        if m.len() != 0 {
            lemma_multiset_empty_len(m);
            assert(m.len() > 0);
            let w = choose|w: V| 0 < m.count(w);
            assert(m.count(w) == 0);
            assert(0 < m.count(w));
            assert(false);
        }
    }

}

}
