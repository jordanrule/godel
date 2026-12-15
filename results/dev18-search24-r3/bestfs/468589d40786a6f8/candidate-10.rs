use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        if m.len() != 0 {
            lemma_multiset_nonempty_implies_exists_positive_count::<V>(m);
            let v = choose |v| 0 < m.count(v);
            assert(m.count(v) != 0);
        }
    }

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        if m.len() == 0 {
            lemma_multiset_empty_implies_all_counts_zero::<V>(m);
        }
    }
}

proof fn lemma_multiset_nonempty_implies_exists_positive_count<V>(m: Multiset<V>)
    ensures m.len() > 0 ==> exists |v| 0 < m.count(v),
{
    reveal(lemma_multiset_empty_len::<V>);
    assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
}

proof fn lemma_multiset_empty_implies_all_counts_zero<V>(m: Multiset<V>)
    ensures m.len() == 0 ==> (forall |v| m.count(v) == 0),
{
    reveal(lemma_multiset_empty_len::<V>);
    assert(m =~= Multiset::empty());
    assert(forall |v| m.count(v) == 0);
}

}