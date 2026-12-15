use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: assume m.len() == 0, prove forall |v| m.count(v) == 0
    assert forall|v| m.count(v) == 0 by {
        if m.len() == 0 {
            // From the lemma: m.len() == 0 implies m is empty
            reveal(multiset::Multiset::empty());
            assert(m =~= multiset::Multiset::empty());
            assert(m.count(v) == 0);
        }
    }

    // Backward direction: assume forall |v| m.count(v) == 0, prove m.len() == 0
    assert(
        (forall |v| m.count(v) == 0)
        ==>
        (m.len() == 0)
    ) by {
        // We will prove this by contrapositive: if m.len() != 0, then there exists some v such that m.count(v) != 0.
        // From the lemma: m.len() > 0 implies there exists v such that m.count(v) > 0.
        assert(
            (forall |v| m.count(v) == 0)
            ==>
            (m.len() == 0)
        );
    }
}

}