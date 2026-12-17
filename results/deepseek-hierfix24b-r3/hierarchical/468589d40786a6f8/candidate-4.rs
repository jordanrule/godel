use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

proof fn godel_subgoal_0<V>(m: Multiset<V>)
    ensures m.len() == 0 ==> (forall |v: V| m.count(v) == 0),
{
    if m.len() == 0 {
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert forall |v: V| m.count(v) == 0 by {
            assert(m.count(v) == Multiset::empty().count(v));
            assert(Multiset::empty().count(v) == 0);
        }
    }
}

proof fn godel_subgoal_1<V>(m: Multiset<V>)
    ensures m.len() > 0 ==> (exists |v: V| m.count(v) > 0),
{
    lemma_multiset_empty_len(m);
}

proof fn godel_subgoal_2<V>(m: Multiset<V>)
    ensures (forall |v: V| m.count(v) == 0) ==> m.len() == 0,
{
    if m.len() > 0 {
        godel_subgoal_1(m);
        assert(exists |v: V| m.count(v) > 0);
        let v = choose |v: V| m.count(v) > 0;
        assert(m.count(v) > 0);
        assert(!(forall |w: V| m.count(w) == 0));
    }
    assert((forall |v: V| m.count(v) == 0) ==> m.len() == 0);
}

proof fn lemma_len_zero_implies_all_counts_zero<V>(m: Multiset<V>)
    ensures m.len() == 0 ==> (forall |v: V| m.count(v) == 0),
{
    godel_subgoal_0(m);
}

proof fn lemma_all_counts_zero_implies_len_zero<V>(m: Multiset<V>)
    ensures (forall |v: V| m.count(v) == 0) ==> m.len() == 0,
{
    godel_subgoal_2(m);
}

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    lemma_len_zero_implies_all_counts_zero(m);
    lemma_all_counts_zero_implies_len_zero(m);
    assert((forall |v: V| m.count(v) == 0) == (m.len() == 0));
}

}
