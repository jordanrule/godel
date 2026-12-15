use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |m: Multiset<V>| (forall |v| m.count(v) == 0) ==> (m.len() == 0);
    let right_to_left = |m: Multiset<V>| (m.len() == 0) ==> (forall |v| m.count(v) == 0);

    assert(left_to_right(m));
    assert(right_to_left(m));

    // Prove left to right: if forall v, m.count(v) == 0, then m.len() == 0
    assert(forall |v| m.count(v) == 0 ==> m.len() == 0) by {
        assert(forall |v| m.count(v) == 0) by {
            // The assumption is that for all v, count(v) == 0.
            // So we can show that m.len() == 0.
            reveal(Multiset::empty());
            assert(m.len() == 0 <==> m =~= Multiset::empty()) by {
                lemma_multiset_empty_len(m);
            }
            assert(m =~= Multiset::empty());
            assert(m.len() == 0);
        }
    };

    // Prove right to left: if m.len() == 0, then forall v, m.count(v) == 0
    assert(m.len() == 0 ==> forall |v| m.count(v) == 0) by {
        assert(m.len() == 0) by {
            // We're assuming that m is empty, so all counts must be zero.
            lemma_multiset_empty_len(m);
        }
        assert(forall |v| m.count(v) == 0) by {
            // If m is empty, then m.count(v) == 0 for all v.
            // This follows from the fact that empty multiset has no elements.
            let m_empty = Multiset::empty();
            assert(m =~= m_empty);
            assert(m_empty.len() == 0);
            assert(forall |v| m_empty.count(v) == 0);
        }
    };
}

}