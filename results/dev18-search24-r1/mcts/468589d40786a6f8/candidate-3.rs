use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        // Forward direction: if m.len() == 0, then forall v, m.count(v) == 0
        assert(m.len() == 0 ==> (forall |v| m.count(v) == 0)) by {
            if m.len() == 0 {
                reveal(Multiset::empty());
                assert(m =~= Multiset::empty()) by {
                    lemma_multiset_empty_len(m);
                }
                assert(forall |v| m.count(v) == 0) by {
                    assert(forall |v| m.count(v) == Multiset::empty().count(v)) by {
                        assert forall |v| m.count(v) == Multiset::empty().count(v) by {
                            // Since m =~= Multiset::empty(), their count functions are equal
                            // The count of any element in an empty multiset is 0
                            assert(m.count(v) == Multiset::empty().count(v) == 0);
                        }
                    }
                }
            }
        }

        // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
        assert((forall |v| m.count(v) == 0) ==> m.len() == 0) by {
            if forall |v| m.count(v) == 0 {
                // If all counts are 0, then m must be empty
                assert(m =~= Multiset::empty()) by {
                    // We know that if all elements have count 0, then m is empty
                    // This can be derived from the definition or properties of Multiset
                    // But since we don't have direct access to that lemma,
                    // we will reason by contradiction or directly use properties

                    // From lemma_multiset_empty_len:
                    // m.len() == 0 <==> m =~= Multiset::empty()
                    // So if m is empty, then m.len() == 0
                    // But we're given that all counts are 0, which means m is empty.
                    // Hence m.len() == 0
                    lemma_multiset_empty_len(m);
                    assert(m =~= Multiset::empty());
                }
                assert(m.len() == 0);
            }
        }
    }
}

}
