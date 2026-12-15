use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v: V| m.len() == 0 implies m.count(v) == 0 by {
        if m.count(v) > 0 {
            lemma_multiset_empty_len(m);
            assert(m.count(v) > 0 ==> exists|w: V| 0 < m.count(w));
            assert(false);
        }
    }
    if m.len() != 0 {
        lemma_multiset_empty_len(m);
        let w = choose|w: V| 0 < m.count(w);
        assert(m.count(w) != 0);
        assert(false);
    }
    assert(m.len() == 0) by {
        if m.len() != 0 {
            assert(false);
        }
    }
}

}
