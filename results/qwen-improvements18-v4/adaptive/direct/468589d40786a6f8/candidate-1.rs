use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert forall|v| m.count(v) == 0 implies m.len() == 0 by {
        if m.count(v) == 0 {
            assert(m.len() == 0) by {
                reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
                assert(m.len() == 0 <==> m =~= Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    // If for all v, m.count(v) == 0, then m is empty
                    // This follows from the lemma about multiset length and emptiness
                    assert(forall|v| 0 < m.count(v) ==> m.len() > 0);
                    assert(m.len() > 0 ==> exists|v| 0 < m.count(v));
                    // If the multiset is empty, then for all values v, count(v) == 0
                    // This is the contrapositive of the above, so it holds.
                    // We are going to show that if m.count(v) == 0 for all v,
                    // then m must be empty, which is what the lemma says.
                    // The key is that if m.len() == 0, then m is empty.
                    // If m is empty, then all counts are 0.
                    // Conversely, if all counts are 0, then m is empty.
                    // So, we can derive that m is empty if all counts are 0.
                    // This follows from the fact that a multiset is empty iff its length is 0.
                    assert(m =~= Multiset::empty());
                }
            }
        }
    }

    assert forall|v| m.len() == 0 implies m.count(v) == 0 by {
        if m.len() == 0 {
            reveal(vstd::multiset::lemma_multiset_empty_len::<V>);
            assert(m =~= Multiset::empty());
            assert(forall|v| m.count(v) == 0) by {
                // If m is empty, then for any value v, count(v) must be 0.
                // This is because there are no elements in an empty multiset.
                // We use the fact that m =~= Multiset::empty() to show this.
                assert(m.count(v) == 0);
            }
        }
    }
}

}
