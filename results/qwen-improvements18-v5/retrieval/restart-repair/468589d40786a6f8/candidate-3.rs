use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
            // If for all v, count(v) == 0, then the multiset is empty
            // The lemma_multiset_empty_len tells us that m.len() == 0 iff m =~= Multiset::empty()
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            if m.len() != 0 {
                // If m.len() != 0, then by lemma_multiset_empty_len, m != Multiset::empty()
                // So there exists some v such that count(v) > 0
                let v = choose|v| 0 < m.count(v);
                assert(m.count(v) > 0);
                assert(m.count(v) != 0);
                assert(false);
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // If m.len() == 0, then by lemma_multiset_empty_len, m =~= Multiset::empty()
        // So for all v, count(v) == 0
        reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
        if m.len() == 0 {
            assert forall|v| m.count(v) == 0 by {
                // Since m is empty, every count must be 0
                assert(m.count(v) == 0);
            }
        }
    };
}

}
