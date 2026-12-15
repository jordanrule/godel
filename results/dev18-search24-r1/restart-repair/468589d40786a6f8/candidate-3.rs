use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: assume m.len() == 0, prove forall |v| m.count(v) == 0
    assert(
        forall |v: V| m.count(v) == 0
    ) by {
        assert(m.len() == 0) by {
            // This is the assumption we're making for this direction
        };
        // From the lemma: m.len() == 0 implies forall |v| m.count(v) == 0
        // Using lemma_multiset_empty_len
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        assert(forall |v: V| m.count(v) == Multiset::empty().count(v));
        assert(forall |v: V| Multiset::empty().count(v) == 0);
        assert(forall |v: V| m.count(v) == 0);
    };

    // Backward direction: assume forall |v| m.count(v) == 0, prove m.len() == 0
    assert(m.len() == 0) by {
        // We know that for all v, m.count(v) == 0
        assert(forall |v: V| m.count(v) == 0);
        // From the lemma: if forall |v| m.count(v) == 0, then m.len() == 0
        // This follows from the fact that multiset length equals sum of counts,
        // and if each count is zero, then sum is zero.
        assert(m.len() == 0) by {
            // If all counts are zero, then total count is zero.
            // By lemma_multiset_empty_len:
            // m.len() == 0 <==> m =~= Multiset::empty()
            // Since all elements have count 0, m must be empty.
            let empty = Multiset::empty();
            assert(m =~= empty) by {
                // For any element v, m.count(v) == 0 == empty.count(v)
                assert(forall |v: V| m.count(v) == empty.count(v));
                // Extensionality of multiset
                assert(m =~= empty);
            };
            assert(m.len() == empty.len());
            assert(empty.len() == 0);
            assert(m.len() == 0);
        };
    };
}

}