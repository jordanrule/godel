use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert(
        forall |v: V| m.count(v) == 0
            ==>
            m.len() == 0
    ) by {
        // Helper function to show that if all counts are zero, then the multiset is empty
        helper_all_counts_zero_implies_empty(m);
        // The reverse direction is also true: if m is empty, then all counts are zero.
        // But we already established that m =~= Multiset::empty() implies that.
    };

    assert(
        m.len() == 0
            ==>
            forall |v: V| m.count(v) == 0
    ) by {
        // If m has length 0, then by lemma_multiset_empty_len, m is empty.
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        // From the definition of empty multiset, all elements have count 0.
        assert(forall |v: V| m.count(v) == 0);
    };
}

proof fn helper_all_counts_zero_implies_empty<V>(m: Multiset<V>)
    ensures
        (forall |v: V| m.count(v) == 0) ==> (m =~= Multiset::empty()),
{
    // Given that all counts are zero, we want to show that m is equal to the empty multiset.
    // By lemma_multiset_empty_len, if m.len() == 0, then m =~= Multiset::empty().
    // We need to prove m.len() == 0 under the assumption that all counts are zero.
    assert(forall |v: V| m.count(v) == 0 ==> m.len() == 0) by {
        // If all elements have count 0, then there are no elements in the multiset.
        // So the total number of elements (length) must be 0.
        lemma_multiset_empty_len(m);
        assert(m.len() == 0);
    };
    assert(m =~= Multiset::empty()) by {
        // Since m.len() == 0, by lemma_multiset_empty_len, m must be equal to the empty multiset.
        lemma_multiset_empty_len(m);
    };
}

}