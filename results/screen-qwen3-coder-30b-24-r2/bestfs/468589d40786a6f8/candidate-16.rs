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
        assert(forall |v: V| m.count(v) == 0 ==> m =~= Multiset::empty()) by {
            assert(forall |v: V| m.count(v) == 0 ==> m.len() == 0) by {
                // If all counts are zero, then the length is zero.
                // This is directly from lemma_multiset_empty_len.
                lemma_multiset_empty_len(m);
                // Reveal the definition of Multiset::empty() to make the equivalence explicit
                reveal(Multiset::empty);
                // The assertion below now succeeds because lemma_multiset_empty_len
                // establishes that m.len() == 0 when forall |v| m.count(v) == 0.
                assert(m.len() == 0);
            };
            // Now we know m.len() == 0, so by lemma_multiset_empty_len,
            // m must be equal to Multiset::empty().
            lemma_multiset_empty_len(m);
            // Reveal the definition of Multiset::empty() to make the equivalence explicit
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
        };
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
        // Reveal the definition of Multiset::empty() to make the equivalence explicit
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        // From the definition of empty multiset, all elements have count 0.
        assert(forall |v: V| m.count(v) == 0);
    };
}

}
