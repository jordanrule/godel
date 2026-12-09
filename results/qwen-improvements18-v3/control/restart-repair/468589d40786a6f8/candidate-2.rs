use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        // If all counts are zero, then the multiset is empty
        // Use lemma_multiset_empty_len
        reveal(Multiset::empty);
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_empty_len,
            // there exists some value v such that m.count(v) > 0
            assert(m.len() > 0) by {
                reveal(Multiset::empty);
                assert(m.len() == 0 <==> m =~= Multiset::empty()) by {
                    // This is a direct application of lemma_multiset_empty_len
                    lemma_multiset_empty_len(m);
                };
                assert(m.len() != 0) by {
                    // Since m is not empty, m.len() > 0
                    assert(m.len() > 0) by {
                        lemma_multiset_empty_len(m);
                    };
                };
            };
            // But we assumed all counts are zero, contradiction
            // So m must be empty, i.e., m.len() == 0
        }
        // If m.len() == 0, then we are done
    };

    // Prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            // If m is empty, then by definition, all counts must be zero
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            };
            assert(m.count(v) == 0) by {
                // Since m is empty, it contains no elements, so count of any element is 0
                // This is a consequence of the definition of empty multiset
                assert(m =~= Multiset::empty());
                // For any value v, the count in an empty multiset is 0
                // This is implicitly true by the definition of empty multiset
            };
        }
    };
}

}