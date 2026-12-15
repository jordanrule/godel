use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_implies_right = || {
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0);
        // If forall v, m.count(v) == 0, then m is empty, so m.len() == 0
        assert(m.len() == 0);
    };

    let right_implies_left = || {
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0);
        // If m.len() == 0, then by the lemma about empty multiset,
        // we have that m is empty, so all counts are zero
        assert(m.len() == 0);
        assert(m =~= Multiset::<V>::empty());
        assert forall |v| m.count(v) == 0 by {
            // Since m is empty, it has no elements, so count of any element is 0
            assert(m.count(v) == 0);
        }
    };

    assert(left_implies_right());
    assert(right_implies_left());
}

}