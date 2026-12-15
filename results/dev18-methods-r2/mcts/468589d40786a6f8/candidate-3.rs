use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |m: Multiset<V>| (forall |v| m.count(v) == 0) == (m.len() == 0);
    assert(left_to_right(m)) by {
        // prove left to right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
            assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
                assert forall |v| m.count(v) == 0 implies m.len() == 0 by {
                    if m.len() != 0 {
                        // If m.len() != 0, then by lemma_multiset_empty_len,
                        // there must exist some v such that m.count(v) > 0.
                        // This contradicts the assumption that forall |v| m.count(v) == 0.
                        reveal(multiset::Multiset::empty());
                        assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
                        assert(m.len() > 0);
                        assert(exists |v| 0 < m.count(v));
                        choose |v| 0 < m.count(v) => {
                            assert(m.count(v) > 0);
                            assert(m.count(v) != 0);
                        }
                        assert(false); // Contradiction
                    }
                }
            }
        }

        // prove right to left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0) by {
            if m.len() == 0 {
                // By lemma_multiset_empty_len, m is empty iff m.len() == 0.
                // So if m.len() == 0, then m =~= Multiset::empty().
                // In particular, all counts are zero.
                assert(m =~= Multiset::<V>::empty());
                assert(forall |v| m.count(v) == 0) by {
                    assert forall |v| m.count(v) == 0 by {
                        reveal(Multiset::empty());
                        assert(m.count(v) == Multiset::<V>::empty().count(v));
                        assert(Multiset::<V>::empty().count(v) == 0);
                    }
                }
            }
        }
    }
}

}