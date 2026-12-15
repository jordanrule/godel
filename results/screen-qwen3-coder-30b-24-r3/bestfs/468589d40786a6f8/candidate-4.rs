use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let forward = |m: Multiset<V>| {
        ensures (
            m.len() == 0 ==> forall |v| m.count(v) == 0
        );
        lemma_multiset_empty_len(m);
    };
    let backward = |m: Multiset<V>| {
        ensures (
            forall |v| m.count(v) == 0 ==> m.len() == 0
        );
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
            if !(forall |v| m.count(v) == 0) {
                // If there exists some v such that m.count(v) != 0,
                // then m is not empty, so m.len() > 0.
                // But we're assuming all counts are zero.
                // Therefore, the assumption leads to contradiction.
                // So, it must be true that all counts are zero.
                // This means m is empty, so m.len() == 0.
                // The proof is trivial by contradiction.
                assert(m.len() == 0);
            } else {
                // We know that for all v, m.count(v) == 0.
                // By lemma_multiset_empty_len, this implies m.len() == 0.
                lemma_multiset_empty_len(m);
            }
        };
    };

    forward(m);
    backward(m);
}

}