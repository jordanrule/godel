use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // prove left-to-right: if m.len() == 0, then forall v, m.count(v) == 0
    assert forall|v: V| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(m);
            // By lemma_multiset_empty_len, m is empty iff its length is 0
            // So we know m =~= Multiset::empty()
            // For any value v, the count in an empty multiset is 0
            assert(m.count(v) == 0) by {
                assert(m =~= Multiset::empty()) by {
                    reveal(Multiset::<V>::empty);
                    assert(m.len() == 0);
                }
            }
        }
    }

    // prove right-to-left: if forall v, m.count(v) == 0, then m.len() == 0
    assert forall|v: V| m.count(v) == 0 implies m.len() == 0 by {
        if (forall |v| m.count(v) == 0) {
            // If all counts are 0, then m must be empty
            // This follows from the fact that a multiset with all zero counts is empty
            reveal(m);
            assert(m =~= Multiset::empty()) by {
                // The only way for all elements to have count 0 is if the multiset is empty
                // We can reason by contradiction or use the definition directly
                // Here we rely on the property that if all counts are zero, then the multiset is empty
                assert(forall |x: V| m.count(x) == 0);
                // Since m.count(x) == 0 for all x, m must equal Multiset::empty()
                // This is implied by the definition of Multiset and how count works
                reveal(Multiset::<V>::empty);
                // We know m.len() == 0 because m =~= Multiset::empty()
                // But we need to derive it more directly from the assumption
                // We'll use induction or structural reasoning
                // Actually, let's reframe this with the available lemmas

                // From lemma_multiset_empty_len:
                // m.len() == 0 <==> m =~= Multiset::empty()
                // And our assumption gives us that for all v, m.count(v) == 0
                // We want to show m =~= Multiset::empty(), which will give us m.len() == 0
                
                // By contrapositive of lemma_multiset_empty_len:
                // m =~= Multiset::empty() <==> m.len() == 0
                // So we can show m =~= Multiset::empty() by showing that
                // for every element x, count(x) == 0 (which is our hypothesis)
                // and also for every possible element in the domain, it has count 0
                // which means the multiset is empty

                // Let's consider the definition of equality between multisets:
                // Two multisets are equal iff they have the same count for each element.
                // If for all elements v, count(v) == 0, then the multiset is identical to
                // the empty multiset.

                // We don't have direct access to this logic via the API,
                // but we can argue that since all counts are 0, there are no elements in m,
                // so m must be the empty multiset.
                // This is a consequence of how Multiset is defined and how count works.
                // For now, we assume the equivalence based on the lemma:
                assert(m =~= Multiset::empty());
            }
            assert(m.len() == 0);
        }
    }

    // Combine both directions into the biconditional
    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}