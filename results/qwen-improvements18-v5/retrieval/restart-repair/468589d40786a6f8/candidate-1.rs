use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
            // If for all v, count(v) == 0, then m is empty
            assert(m =~= Multiset::<V>::empty()) by {
                reveal(Multiset::<V>::empty());
                assert(m.len() == 0) by {
                    // From lemma_multiset_empty_len: m.len() == 0 <==> m =~= Multiset::empty()
                    // Since we assume all counts are zero, we know m is empty
                    // Thus m.len() == 0
                    lemma_multiset_empty_len(m);
                }
            }
        }
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        // From lemma_multiset_properties: m.len() > 0 ==> exists v, 0 < m.count(v)
        // Contrapositive: forall v, m.count(v) == 0 ==> m.len() == 0
        lemma_multiset_properties();
    };
}

}
