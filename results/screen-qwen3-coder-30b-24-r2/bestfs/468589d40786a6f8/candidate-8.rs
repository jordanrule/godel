use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Direction 1: (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    assert(
        (forall |v| m.count(v) == 0)
        ==>
        (m.len() == 0)
    ) by {
        if forall |v| m.count(v) == 0 {
            // If all counts are zero, then the multiset is empty
            assert(m =~= Multiset::empty()) by {
                reveal(Multiset::empty);
                assert(forall |v| m.count(v) == 0 ==> m.count(v) == Multiset::empty().count(v));
                assert(m =~= Multiset::empty());
            };
            assert(m.len() == 0) by {
                reveal(Multiset::empty);
                assert(m.len() == Multiset::<V>::empty().len());
                assert(Multiset::<V>::empty().len() == 0);
            }
        }
    };

    // Direction 2: (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    assert(
        (m.len() == 0)
        ==>
        (forall |v| m.count(v) == 0)
    ) by {
        if m.len() == 0 {
            // If the multiset has length 0, then it must be empty
            assert(m =~= Multiset::empty()) by {
                reveal(Multiset::empty);
                assert(m.len() == 0 ==> m =~= Multiset::empty());
            };
            // In an empty multiset, all counts must be zero
            assert(forall |v| m.count(v) == 0) by {
                lemma_empty_multiset_has_all_zero_counts(m);
            }
        }
    }
}

proof fn lemma_empty_multiset_has_all_zero_counts<V>(m: Multiset<V>)
    requires m =~= Multiset::empty(),
    ensures forall |v| m.count(v) == 0,
{
    assert(forall |v| m.count(v) == 0) by {
        let v = choose |v| true;
        assert(m.count(v) == Multiset::empty().count(v));
        assert(Multiset::empty().count(v) == 0);
        assert(m.count(v) == 0);
    }
}

}