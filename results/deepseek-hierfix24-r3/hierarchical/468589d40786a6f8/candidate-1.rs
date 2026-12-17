use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

proof fn godel_subgoal_0<V>(v: V)
    ensures Multiset::<V>::empty().count(v) == 0,
{
    assert(Multiset::<V>::empty().count(v) == 0);
}

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
}

}
