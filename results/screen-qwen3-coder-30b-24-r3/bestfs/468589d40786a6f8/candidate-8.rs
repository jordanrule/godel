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
        // If m.len() == 0, then m is empty.
        // By lemma_multiset_empty_len, we know m =~= Multiset::empty().
        // So there are no elements in m, so all counts are 0.
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0) by {
            // For any value v, since m is empty, it cannot contain v,
            // so m.count(v) must be 0.
            assert forall |v| m.count(v) == 0 by {
                // From lemma_multiset_empty_len, m.len() == 0 implies m =~= Multiset::empty(),
                // which means m.count(v) == 0 for all v.
                let empty = Multiset::empty();
                assert(m =~= empty);
                assert(empty.count(v) == 0);
                assert(m.count(v) == empty.count(v));
            }
        }
    };

    // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        // If all counts are 0, then m contains no elements.
        // We can reason via contradiction or by noting that
        // m.to_multiset().len() == m.len(), and if all counts are 0,
        // then m.to_multiset() is empty, hence m.len() == 0.
        if m.len() != 0 {
            // Assume m.len() > 0, then by lemma_multiset_empty_len,
            // there exists some value v such that m.count(v) > 0.
            // But we assumed that all counts are 0, contradiction.
            assert(exists |v| 0 < m.count(v)) by {
                // This follows from the definition of non-empty multiset.
                // If m.len() > 0, then m is not empty, so there exists an element.
                assert(m.len() > 0);
                assert(m =~= m.to_multiset());
                let s = m.to_multiset();
                assert(s.len() == m.len());
                assert(s.len() > 0);
                // From lemma_multiset_empty_len, if len > 0, then there exists v such that count(v) > 0.
                assert(exists |v| 0 < s.count(v));
                // Since s = m.to_multiset(), and m.count(v) == s.count(v), we get the same conclusion.
                choose |v| 0 < m.count(v);
            };
            // Contradiction with assumption that all counts are 0.
            assert(false);
        }
    };
}

}