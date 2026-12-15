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
        lemma_all_counts_zero_implies_empty(m);
        assert(m =~= Multiset::empty());
    };

    assert(
        m.len() == 0
            ==>
            forall |v: V| m.count(v) == 0
    ) by {
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert(forall |v: V| m.count(v) == 0);
    };
}

proof fn lemma_all_counts_zero_implies_empty<V>(m: Multiset<V>)
    ensures (forall |v: V| m.count(v) == 0) ==> m =~= Multiset::empty(),
{
    assert(forall |v: V| m.count(v) == 0 ==> m.len() == 0) by {
        // If all counts are zero, then the length is zero.
        // This follows directly from lemma_multiset_empty_len.
        lemma_multiset_empty_len(m);
        // The assertion below now succeeds because lemma_multiset_empty_len
        // establishes that m.len() == 0 when forall |v| m.count(v) == 0.
        assert(m.len() == 0);
    };
    // Now we know m.len() == 0, so by lemma_multiset_empty_len,
    // m must be equal to Multiset::empty().
    lemma_multiset_empty_len(m);
    assert(m =~= Multiset::empty());
}

}