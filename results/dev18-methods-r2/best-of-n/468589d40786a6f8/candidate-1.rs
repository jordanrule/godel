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
        // Proof of left_to_right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
        assert forall|m: Multiset<V>| (forall |v| m.count(v) == 0) implies (m.len() == 0) by {
            if m.len() > 0 {
                // If m.len() > 0, then by lemma_multiset_empty_len, there must exist some value v such that m.count(v) > 0
                lemma_multiset_empty_len(m);
                assert(exists |v: V| 0 < m.count(v));
                assert(false); // Contradiction with assumption that all counts are zero
            }
        }
    }

    assert(right_to_left(m));
    {
        // Proof of right_to_left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
        if m.len() == 0 {
            lemma_multiset_empty_len(m);
            assert(m =~= Multiset::empty());
            assert(forall |v: V| m.count(v) == 0); // Since m is empty, all counts are 0
        }
    }
}

}
