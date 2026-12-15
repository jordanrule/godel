use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v: V| m.count(v) == 0) == (m.len() == 0),
{
    let left_implies_right = || {
        assert(forall |v: V| m.count(v) == 0 ==> m.len() == 0);
        assert(m.len() == 0 ==> forall |v: V| m.count(v) == 0);
        assert((forall |v: V| m.count(v) == 0) ==> (m.len() == 0));
    };

    let right_implies_left = || {
        assert(m.len() == 0 ==> forall |v: V| m.count(v) == 0);
        assert((m.len() == 0) ==> (forall |v: V| m.count(v) == 0));
    };

    left_implies_right();
    right_implies_left();
}

}