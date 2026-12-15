use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    let left_to_right = |v: V| {
        assert(m.count(v) == 0);
    };
    assert(forall |v| m.count(v) == 0) by {
        assert forall |v| m.count(v) == 0 by {
            // If m.len() == 0, then by lemma_multiset_empty_len,
            // we know that m =~= Multiset::empty(), so all counts are 0.
            if m.len() == 0 {
                reveal(m);
                assert(m =~= Multiset::empty());
                assert(m.count(v) == 0);
            }
        }
    };

    let right_to_left = || {
        // If forall v, m.count(v) == 0, then m must be empty.
        assert(m.len() == 0) by {
            if !(m.len() == 0) {
                // Assume m.len() > 0, then there exists some value v such that m.count(v) > 0.
                assert(m.len() > 0) by {
                    reveal(m);
                    assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
                };
                let v = choose |v| 0 < m.count(v);
                assert(0 < m.count(v));
                assert(m.count(v) != 0);
                assert(!(forall |v| m.count(v) == 0));
                assert(false);
            }
        };
    };

    assert((forall |v| m.count(v) == 0) ==> (m.len() == 0)) by {
        right_to_left();
    };

    assert((m.len() == 0) ==> (forall |v| m.count(v) == 0)) by {
        left_to_right;
    };

    assert((forall |v| m.count(v) == 0) == (m.len() == 0));
}

}
