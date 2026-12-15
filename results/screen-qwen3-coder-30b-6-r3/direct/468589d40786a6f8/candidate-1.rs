use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_implies_right = |m: Multiset<V>| (forall |v| m.count(v) == 0) ==> (m.len() == 0);
    let right_implies_left = |m: Multiset<V>| (m.len() == 0) ==> (forall |v| m.count(v) == 0);

    assert(left_implies_right(m));
    {
        // prove (forall |v| m.count(v) == 0) ==> (m.len() == 0)
        assert forall |v| m.count(v) == 0 by {
            // If all counts are zero, then len must be zero
            reveal(multiset::lemma_multiset_empty_len::<V>);
            if m.len() != 0 {
                assert(m.len() > 0);
                assert(exists |v| 0 < m.count(v));
                assert(false);
            }
        }
    }

    assert(right_implies_left(m));
    {
        // prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
        reveal(multiset::lemma_multiset_empty_len::<V>);
        if m.len() == 0 {
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        }
    }
}

}