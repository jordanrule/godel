use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Prove left-to-right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.len() != 0 {
            // If m.len() != 0, then by lemma_multiset_empty_len, there exists some value v
            // such that m.count(v) > 0. This contradicts the assumption that all counts are zero.
            lemma_multiset_empty_len(m);
            assert(m.len() == 0 <==> m =~= Multiset::empty());
            assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
            // The assumption is that forall v, m.count(v) == 0
            // So, we can't have m.len() > 0 because that would imply some element has count > 0
            // Hence, we must have m.len() == 0
            assert(false); // contradiction
        }
    }

    // Prove right-to-left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    if m.len() == 0 {
        // If the multiset has length 0, it must be empty.
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert(forall |v| m.count(v) == 0);
    }
}

}