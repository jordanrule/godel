use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |m: Multiset<V>| {
        ensures (forall |v| m.count(v) == 0) == (m.len() == 0);
        if m.len() == 0 {
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        } else {
            assert(m.len() > 0);
            assert(exists |v| 0 < m.count(v));
            assert(!forall |v| m.count(v) == 0);
        }
    };
    left_to_right(m);

    let right_to_left = |m: Multiset<V>| {
        ensures (forall |v| m.count(v) == 0) == (m.len() == 0);
        if forall |v| m.count(v) == 0 {
            assert(m =~= Multiset::empty());
            assert(m.len() == 0);
        } else {
            assert(!forall |v| m.count(v) == 0);
            assert(exists |v| 0 < m.count(v));
            assert(m.len() > 0);
        }
    };
    right_to_left(m);
}

}
