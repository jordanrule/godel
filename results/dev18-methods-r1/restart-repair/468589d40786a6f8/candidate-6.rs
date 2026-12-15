use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_implies_right = || {
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0);
        // If forall v. m.count(v) == 0, then m is empty, so m.len() == 0
        // This follows from the lemma: if all counts are zero, then length is zero.
        // We can directly use the multiset lemma.
        reveal(Multiset::<V>::empty());
        assert(m =~= Multiset::<V>::empty());
        assert(m.len() == 0);
    };

    let right_implies_left = || {
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0);
        // If m.len() == 0, then m must be empty, which means all elements have count 0.
        // This is the contrapositive of the forward direction.
        // We use the fact that empty multiset has count 0 for all values.
        reveal(Multiset::<V>::empty());
        assert(m =~= Multiset::<V>::empty());
        assert(forall |v| m.count(v) == 0);
    };

    assert(left_implies_right());
    assert(right_implies_left());

    // Now we establish the biconditional:
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}