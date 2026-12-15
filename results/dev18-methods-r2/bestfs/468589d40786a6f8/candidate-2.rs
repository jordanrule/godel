use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert(
        (m.len() == 0) ==> (forall |v: V| m.count(v) == 0)
    ) by {
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            assert(forall |v: V| m.count(v) == 0) by {
                assert forall |v: V| m.count(v) == 0 by {
                    assert(m.count(v) == Multiset::empty().count(v));
                }
            }
        }
    }

    // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v: V| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        if !(forall |v: V| m.count(v) == 0) {
            // This case is vacuously true since we're proving implication
        } else {
            // We know that for all v, m.count(v) == 0
            // So m is equivalent to the empty multiset
            let empty_m = Multiset::empty();
            assert(m =~= empty_m) by {
                // Since for all v, m.count(v) == 0, it follows that m is empty
                // Use the fact that two multisets are equal iff they have the same count for each element
                assert(forall |v: V| m.count(v) == empty_m.count(v)) by {
                    assert forall |v: V| m.count(v) == empty_m.count(v) by {
                        assert(m.count(v) == 0);
                        assert(empty_m.count(v) == 0);
                    }
                }
            }
            assert(m.len() == 0) by {
                reveal(Multiset::empty);
                assert(m.len() == empty_m.len());
                assert(empty_m.len() == 0);
            }
        }
    }
}

}