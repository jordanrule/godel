use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert(
        (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    ) by {
        if m.len() == 0 {
            // If the multiset is empty, then by the lemma about empty multisets,
            // we know that there are no elements in it.
            reveal(multiset::Multiset::<V>::empty());
            assert(m =~= multiset::Multiset::empty()) by {
                // The empty multiset has length 0, and we're assuming m has length 0.
                // So m must be the empty multiset.
                // By the lemma, if a multiset has length 0, it is equal to the empty multiset.
                // Then, by the definition of the empty multiset, all element counts are 0.
                lemma_multiset_empty_len(m);
            }
            // Now, since m is the empty multiset, for any value v, the count of v in m is 0.
            assert(forall |v| m.count(v) == 0) by {
                let v = choose |v| true;
                // Since m is empty, it cannot contain any element.
                assert(m.count(v) == 0) by {
                    // We can use the fact that m is equal to the empty multiset.
                    // In the empty multiset, every element has count 0.
                    assert(m =~= multiset::Multiset::empty());
                    assert(m.count(v) == multiset::Multiset::empty().count(v));
                    assert(multiset::Multiset::empty().count(v) == 0);
                }
            }
        }
    }

    // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        if !(forall |v| m.count(v) == 0) {
            // This case is vacuously true because the antecedent is false.
            // However, we still want to reason about what happens when the antecedent is true.
        } else {
            // Assume that for all v, m.count(v) == 0.
            // Then, by the definition of the multiset length being the sum over all counts,
            // m.len() should be 0.
            // But we also have that if a multiset has length 0, it must be empty.
            // And if it's empty, then all counts are 0.
            // This is consistent with our assumption.
            // Let’s prove directly:
            // From the lemma about insert, we know that inserting an element increases the size.
            // So if we had any element with a non-zero count, we'd have a non-zero length.
            // So if all counts are zero, the total count must be zero.
            // But how do we connect that to m.len()?
            // We'll use the fact that a multiset can be viewed as a sequence of elements.
            // For any multiset m, there exists a sequence s such that m.to_multiset() == s.
            // If m has length 0, then s must be empty.
            // And if s is empty, then all elements have count 0.
            // Conversely, if all elements have count 0, then the multiset has no elements,
            // so it must have length 0.
            // But we don't have direct access to the underlying sequence.
            // Instead, we'll argue by contradiction or induction.
            // The idea is to show that if there were an element in m, we'd get a contradiction.
            // Or, we can just directly prove that the multiset is empty by showing it's equivalent to empty.
            // Let’s try to prove that if m.count(v) == 0 for all v, then m == empty().
            // That would imply m.len() == 0.
            // Actually, let’s reframe:
            // From lemma_multiset_empty_len, we know:
            // m.len() == 0 <==> m =~= Multiset::empty()
            // From the assumption, we know m.count(v) == 0 for all v.
            // So we can derive that m =~= Multiset::empty(), which implies m.len() == 0.
            // This is a bit circular.
            // Let’s make a more direct approach:
            // Suppose m != empty(), then there exists some element x such that m.count(x) > 0.
            // But we assumed that all counts are 0.
            // Therefore, m must be equal to empty().
            // Hence m.len() == 0.
            // To formalize this:
            let m_len = m.len();
            // Case analysis:
            if m_len > 0 {
                // If m.len() > 0, then there exists some element v such that m.count(v) > 0.
                // But we assumed that all counts are 0.
                // Contradiction.
                assert(false) by {
                    // There exists some v such that m.count(v) > 0.
                    lemma_multiset_empty_len(m);
                    // This means m != empty(), but we assumed all counts are 0,
                    // which implies m == empty().
                    // Contradiction.
                }
            } else {
                // m.len() == 0.
                // Then m =~= empty(), hence m.count(v) == 0 for all v.
                // Which matches our assumption.
                // So the implication holds.
                assert(m.len() == 0);
            }
        }
    }
}

}