use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if len() == 0, then all counts are zero
    assert forall|v: V| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(m);
            // By the lemma about empty multiset, we know that if len() == 0,
            // then m is equal to the empty multiset.
            assert(m =~= Multiset::empty());
            // For any element v, the count in an empty multiset is 0.
            assert(m.count(v) == Multiset::empty().count(v));
            assert(Multiset::empty().count(v) == 0);
            assert(m.count(v) == 0);
        }
    }

    // Reverse direction: if all counts are zero, then len() == 0
    assert forall|v: V| m.count(v) == 0 implies m.len() == 0 by {
        // We will prove this by contradiction.
        // Assume m.count(v) == 0 for all v but m.len() != 0.
        if !(m.len() == 0) {
            // Then there must exist some element with count > 0.
            assert(m.len() > 0);
            // From the lemma about multiset length and non-zero counts,
            // we get a contradiction.
            assert(exists |v: V| 0 < m.count(v));
            let v = choose |v: V| 0 < m.count(v);
            assert(0 < m.count(v));
            assert(m.count(v) != 0);
            // This contradicts the assumption that all counts are zero.
            assert(false);
        }
    }
}

}