use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    // Forward direction: if m.len() == 0, then forall v, m.count(v) == 0
    assert(
        (m.len() == 0) ==> (forall |v| m.count(v) == 0)
    ) by {
        // If m.len() == 0, then by lemma_multiset_empty_len,
        // m is equivalent to Multiset::empty()
        reveal(Multiset::empty);
        assert(m =~= Multiset::empty());
        // For any value v, the count in an empty multiset is 0
        assert(forall |v| m.count(v) == 0) by {
            let v = choose |v| true;
            assert(m.count(v) == Multiset::empty().count(v));
            assert(Multiset::empty().count(v) == 0);
        }
    };

    // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        // If for all v, m.count(v) == 0, then m must be empty.
        // We can show this by contradiction or by using the fact that
        // if there were any elements, their count would be > 0.
        if m.len() > 0 {
            // There exists some element v such that m.count(v) > 0
            assert(exists |v| 0 < m.count(v)) by {
                // By lemma_multiset_empty_len, since m.len() > 0,
                // there exists some value v such that 0 < m.count(v)
                reveal(Multiset::empty);
                assert(m.len() > 0 ==> exists |v| 0 < m.count(v));
            };
            let v = choose |v| 0 < m.count(v);
            assert(0 < m.count(v));
            assert(m.count(v) != 0);
            assert(!(forall |v| m.count(v) == 0));
            // This contradicts our assumption
            assert(false);
        }
    };
}

}