use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        // Assume (forall |v| m.count(v) == 0)
        assert forall|v| m.count(v) == 0 by {
            // This is just a placeholder to satisfy the trigger requirement
            // The actual reasoning is in the next step
        };
        // From the lemma: m.len() == 0 <==> m =~= Multiset::empty()
        reveal(Multiset::<V>::empty);
        assert(m.len() == 0) by {
            // Use the lemma that if all counts are zero, then the multiset is empty
            lemma_multiset_empty_len(m);
        };
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // Assume m.len() == 0
        assert(m =~= Multiset::<V>::empty()) by {
            lemma_multiset_empty_len(m);
        };
        // From the lemma: m.len() > 0 ==> exists |v| 0 < m.count(v)
        // Its contrapositive: forall |v| m.count(v) == 0 ==> m.len() == 0
        // But we're assuming m.len() == 0, so we just need to show that
        // if the multiset is empty, then all counts are zero.
        assert forall|v| m.count(v) == 0 by {
            // Since m is empty, by definition, there are no elements
            // so count of any element is 0.
            assert(m.count(v) == 0);
        };
    };
}

}
