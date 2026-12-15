use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert(
        (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    ) by {
        // If m.len() == 0, then by lemma_multiset_empty_len,
        // m is equivalent to Multiset::empty().
        assert(m =~= Multiset::<V>::empty()) by {
            // By lemma_multiset_empty_len, we know:
            // m.len() == 0 <==> m =~= Multiset::empty()
            // Since m.len() == 0, we have m =~= Multiset::empty()
            lemma_multiset_empty_len(m);
        };
        // For any element v, the count in an empty multiset is 0.
        assert(forall |v| #[trigger] m.count(v) == 0) by {
            let v = choose |v| true;
            assert(m.count(v) == Multiset::<V>::empty().count(v)) by {
                // Since m =~= Multiset::empty(), their counts are equal.
                // The count of any element in an empty multiset is 0.
                assert(Multiset::<V>::empty().count(v) == 0);
            };
        }
    };

    // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        // If all elements have count 0, then the multiset must be empty.
        // We will show this by contradiction.
        // Assume m.len() != 0, so there exists some v such that m.count(v) > 0.
        // But this contradicts the assumption that m.count(v) == 0 for all v.
        if m.len() != 0 {
            // Then by lemma_multiset_empty_len, there exists some v such that m.count(v) > 0.
            lemma_multiset_empty_len(m);
            assert(exists |v| #[trigger] 0 < m.count(v)) by {
                // Since m.len() > 0, there exists an element with positive count.
                assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
            };
            // But we assumed that for all v, m.count(v) == 0.
            // So we derive a contradiction.
            assert(false);
        }
    };

    // Combine both directions into equivalence
    assert((forall |v| #[trigger] m.count(v) == 0) == (m.len() == 0));
}

}