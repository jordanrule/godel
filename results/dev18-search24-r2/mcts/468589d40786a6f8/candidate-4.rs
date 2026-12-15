use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert(
        forall |v| m.count(v) == 0 ==> m.len() == 0
    ) by {
        // Forward direction: if all counts are zero, then length is zero.
        // This follows directly from lemma_multiset_empty_len.
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_empty_len,
            // there exists some value v such that m.count(v) > 0.
            let v = choose |v| 0 < m.count(v);
            assert(m.count(v) > 0);
            assert(m.count(v) != 0);
        }
    };

    assert(
        m.len() == 0 ==> forall |v| m.count(v) == 0
    ) by {
        // Reverse direction: if length is zero, then all counts must be zero.
        // This also follows directly from lemma_multiset_empty_len.
        reveal(Multiset::empty());
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0) by {
            // For any value v, since m is empty, m.count(v) must be 0.
            assert(m.count(v) == 0) by {
                // By lemma_multiset_empty_len, we know m is empty.
                // So for any element v, the count is 0.
                lemma_multiset_empty_len(m);
            };
        };
    };
}

}
