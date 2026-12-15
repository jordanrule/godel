use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_implies_right = |m: Multiset<V>| {
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0);
        assert(m.len() == 0 ==> forall |v| m.count(v) == 0);
    };
    left_implies_right(m);
    
    // Prove the forward direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
        assert(forall |v| m.count(v) == 0 ==> m.len() == 0);
    };
    
    // Prove the reverse direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert(m.len() == 0 ==> forall |v| m.count(v) == 0) by {
        lemma_multiset_empty_len(m);
        assert((m.len() == 0) <==> (m =~= Multiset::empty()));
        assert(forall |v| m.count(v) == 0) by {
            assert forall |v| m.count(v) == 0 by {
                assert(m.count(v) == 0) by {
                    reveal(Multiset::empty);
                    assert(m =~= Multiset::empty());
                    assert(m.count(v) == Multiset::empty().count(v));
                    assert(Multiset::empty().count(v) == 0);
                }
            }
        }
    };
}

}