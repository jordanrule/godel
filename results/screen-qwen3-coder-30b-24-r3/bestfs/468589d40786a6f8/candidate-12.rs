use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        decreases m.len();
        if m.len() != 0 {
            lemma_multiset_empty_len(m);
            assert(m.len() == 0);
        }
    }

    assert m.len() == 0 implies forall|v| m.count(v) == 0 by {
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(forall|v| m.count(v) == 0);
        }
    }
}

proof fn multiset_empty_from_len_zero<V>(m: Multiset<V>)
    requires m.len() == 0,
    ensures m =~= Multiset::empty(),
{
    lemma_multiset_empty_len(m);
}

}