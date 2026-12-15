use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert((forall |v| m.count(v) == 0) == (m.len() == 0)) by {
        // Forward direction: if m.len() == 0, then forall v, m.count(v) == 0
        assert(forall |v| m.count(v) == 0) by {
            assert(m.len() == 0 ==> m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            }
            assert(m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            }
            assert(forall |v| m.count(v) == 0) by {
                // If m is empty, then for any value v, m.count(v) must be 0
                // This follows from the definition of empty multiset
                // Since we have m =~= Multiset::empty(), we know that m.count(v) = 0 for all v
                let v = choose |v| true;
                assert(m.count(v) == 0);
            }
        }

        // Backward direction: if forall v, m.count(v) == 0, then m.len() == 0
        assert(m.len() == 0) by {
            assert(m =~= Multiset::empty()) by {
                // If for all v, m.count(v) == 0, then m must be empty
                // This is because if there were any elements in m, some count would be > 0
                let v = choose |v| m.count(v) > 0;
                if m.count(v) > 0 {
                    // This contradicts our assumption that for all v, m.count(v) == 0
                    // So we must have that for all v, m.count(v) == 0 implies m is empty
                    assert(false);
                }
                // Therefore, m is empty
                lemma_multiset_empty_len(m);
            }
            assert(m.len() == 0) by {
                lemma_multiset_empty_len(m);
            }
        }
    }
}

}
