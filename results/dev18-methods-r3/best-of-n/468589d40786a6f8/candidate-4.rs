use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |m: Multiset<V>| (forall |v| m.count(v) == 0) ==> (m.len() == 0);
    let right_to_left = |m: Multiset<V>| (m.len() == 0) ==> (forall |v| m.count(v) == 0);

    assert(left_to_right(m));
    {
        // prove left to right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
        assert(forall |v| m.count(v) == 0);
        assert(m.len() == 0) by {
            // If all counts are zero, then by lemma_multiset_empty_len,
            // m must be empty, so its length is 0.
            lemma_multiset_empty_len(m);
        }
    }

    assert(right_to_left(m));
    {
        // prove right to left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
        assert(m.len() == 0);
        lemma_multiset_empty_len(m);
        assert(forall |v| m.count(v) == 0) by {
            // If m.len() == 0, then by lemma_multiset_empty_len,
            // we know m =~= Multiset::empty(), so all counts are 0.
            assert(m =~= Multiset::empty());
            assert forall |v| m.count(v) == 0 by {
                assert(m.count(v) == Multiset::empty().count(v));
                assert(Multiset::empty().count(v) == 0);
            }
        }
    }
}

}