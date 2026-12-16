use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

proof fn godel_subgoal_0<V>(m: Multiset<V>)
    requires true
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
    requires true
    ensures (forall |v: V| m.count(v) == 0) ==> m.len() == 0,
{
    if forall |v: V| m.count(v) == 0 {
        lemma_multiset_empty_len(m);
        if m.len() != 0 {
            assert(m.len() > 0);
            assert(exists |v: V| 0 < m.count(v));
            let v: V = choose |v: V| 0 < m.count(v);
            assert(m.count(v) == 0);
            assert(false);
        }
    }
}

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{

    godel_subgoal_0(m);
    godel_subgoal_1(m);
    assert(((forall |v: V| m.count(v) == 0) ==> m.len() == 0)
        && (m.len() == 0 ==> (forall |v: V| m.count(v) == 0)));
    assert((forall |v: V| m.count(v) == 0) == (m.len() == 0));

}

}
