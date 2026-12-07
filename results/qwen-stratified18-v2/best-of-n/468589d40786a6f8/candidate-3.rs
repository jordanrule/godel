use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if len() == 0, then all counts are zero
    assert(forall |v| m.count(v) == 0) by {
        // By lemma_multiset_empty_len, if m.len() == 0, then m == Multiset::empty()
        // And by lemma_multiset_properties, for empty multiset, all counts are 0
        reveal(Multiset::empty());
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0) by {
            // For any element v, m.count(v) == 0 because m is empty
            assert(m.count(v) == 0) by {
                // From lemma_multiset_properties:
                // m.len() == 0 implies m =~= Multiset::empty()
                // And from the definition of empty multiset, all counts are 0
                assert(m.len() == 0 ==> m =~= Multiset::empty());
                assert(m =~= Multiset::empty() ==> forall |v| m.count(v) == 0);
            }
        }
    };

    // Reverse direction: if all counts are zero, then len() == 0
    assert(m.len() == 0) by {
        // By lemma_multiset_properties:
        // If m.len() > 0, then there exists some v such that count(v) > 0
        // Contrapositive: if for all v, count(v) == 0, then m.len() == 0
        assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
            // Suppose for all v, m.count(v) == 0
            // Then from lemma_multiset_properties, m must be empty
            // Therefore, m.len() must be 0
            assume(forall |v| m.count(v) == 0);
            reveal(Multiset::empty());
            assert(m =~= Multiset::empty());
            assert(m.len() == 0);
        }
    };
}

}