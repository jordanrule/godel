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
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_empty_len,
            // there exists some value v such that m.count(v) > 0
            assert(m.len() > 0) by {
                lemma_multiset_empty_len(m);
            };
            // But we assumed all counts are zero, contradiction
            // So m must be empty, i.e., m.len() == 0
        }
        // If m.len() == 0, then we are done
    };

    // Prove (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            // If m is empty, then by lemma_multiset_empty_len,
            // m is equivalent to the empty multiset
            lemma_multiset_empty_len(m);
            // Since m is empty, all counts must be zero
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            };
            // For any value v, the count in an empty multiset is 0
            assert(m.count(v) == 0);
        }
    };
}

}