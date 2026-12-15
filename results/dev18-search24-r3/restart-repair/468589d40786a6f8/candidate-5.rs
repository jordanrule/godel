use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        // Case split on whether m is empty
        if m.len() == 0 {
            // If m is empty, then by lemma_multiset_empty_len, we have that for all v, m.count(v) == 0
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        } else {
            // If m is non-empty, then there exists some element v such that m.count(v) > 0
            // So it cannot be true that for all v, m.count(v) == 0
            assert(m.len() > 0);
            assert(exists |v| 0 < m.count(v));
            assert(!(forall |v| m.count(v) == 0));
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m has length zero, then it must be empty
        if m.len() == 0 {
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0);
        } else {
            // If m is non-empty, we don't know anything about the counts
            // But we're proving the implication, so we can assume the antecedent
            // and show the consequent holds.
            // This case doesn't contribute to the proof because the antecedent is false.
        }
    };
}

}