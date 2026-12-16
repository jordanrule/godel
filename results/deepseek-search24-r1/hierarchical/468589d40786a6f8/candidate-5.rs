use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn godel_subgoal_1<V>(m: Multiset<V>)
    ensures m =~= Multiset::empty() ==> (forall|v: V| m.count(v) == 0);
{
    assert forall|v: V| m =~= Multiset::empty() ==> m.count(v) == 0 by {
        if m =~= Multiset::empty() {
            assert(m.count(v) == Multiset::empty().count(v));
            assert(Multiset::empty().count(v) == 0);
        }
    };
}

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
}

}
