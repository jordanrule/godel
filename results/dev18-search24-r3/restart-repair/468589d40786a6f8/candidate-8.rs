use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |m: Multiset<V>| (forall |v| m.count(v) == 0) ==> (m.len() == 0);
    let right_to_left = |m: Multiset<V>| (m.len() == 0) ==> (forall |v| m.count(v) == 0);

    assert(left_to_right(m));
    {
        // prove left_to_right: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
        assert forall |m: Multiset<V>| (forall |v| m.count(v) == 0) implies (m.len() == 0) by {
            if m.len() != 0 {
                // If m.len() != 0, then by lemma_multiset_empty_len, there must exist some value v
                // such that m.count(v) > 0. But we assumed all counts are zero.
                assert(m.len() > 0) by {
                    reveal(Multiset::<V>::empty());
                    assert(m.len() == 0 <==> m =~= Multiset::empty());
                    assert(m.len() != 0);
                }
                assert(exists |v: V| 0 < m.count(v)) by {
                    reveal(Multiset::<V>::empty());
                    assert(m.len() > 0 ==> exists |v: V| 0 < m.count(v));
                }
                assert(false) by {
                    let v = choose |v: V| 0 < m.count(v);
                    assert(m.count(v) == 0);
                    assert(0 < m.count(v));
                }
            }
        }
    }

    assert(right_to_left(m));
    {
        // prove right_to_left: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
        assert forall |m: Multiset<V>| (m.len() == 0) implies (forall |v| m.count(v) == 0) by {
            if m.len() == 0 {
                reveal(Multiset::<V>::empty());
                assert(m =~= Multiset::empty());
                assert(forall |v| m.count(v) == 0) by {
                    assert((forall |v| m.count(v) == 0) <==> (m.len() == 0) <==> (m =~= Multiset::empty()));
                    assert(m =~= Multiset::empty());
                    assert(m.len() == 0);
                }
            }
        }
    }
}

}