use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    if m.len() == 0 {
        // Forward direction: len == 0 implies every count is 0.
        // From the empty-len lemma we get m =~= Multiset::empty(),
        // and extensional equality of multisets gives equal counts.
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        assert forall|v: V| m.count(v) == 0 by {
            assert(m =~= Multiset::empty());
        };
    } else {
        // Backward direction (contrapositive): len > 0 implies some count > 0.
        assert(m.len() > 0);
        lemma_multiset_empty_len(m);
        // The lemma gives exists |v| 0 < m.count(v);
        // mention the trigger to instantiate it, then pick the witness.
        assert(m.len() > 0 ==> exists|v: V| 0 < m.count(v));
        let w = choose|v: V| m.count(v) > 0;
        assert(m.count(w) > 0);
        assert(!(forall|v: V| m.count(v) == 0));
    }
}

}