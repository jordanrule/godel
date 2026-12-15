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
        if m.len() == 0 {
            reveal(Multiset::empty);
            assert(m =~= Multiset::empty());
            assert(forall |v| m.count(v) == 0) by {
                // For any value v, count in empty multiset is 0
                let v = choose |v| true;
                assert(m.count(v) == Multiset::empty().count(v));
                assert(Multiset::empty().count(v) == 0);
            }
        }
    }

    // Reverse direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        if !(forall |v| m.count(v) == 0) {
            // This case is vacuously true, so we don't need to handle it.
        } else {
            // We know that for all v, m.count(v) == 0
            // By lemma_multiset_empty_len:
            // m.len() == 0 <==> m =~= Multiset::empty()
            // Since all counts are 0, m must be empty.
            assert(m =~= Multiset::empty()) by {
                // The multiset is empty because all elements have count 0
                let s = m.to_seq();
                assert(s.len() == m.len());
                assert(s.to_multiset() == m);
                assert(forall |x| s.contains(x) ==> s.to_multiset().count(x) > 0) by {
                    let x = choose |x| true;
                    if s.contains(x) {
                        assert(s.to_multiset().count(x) > 0);
                    }
                }
                // But since all counts are 0, this is impossible unless s is empty.
                // So s.len() == 0 which implies m.len() == 0.
                assert(s.len() == 0) by {
                    assert(forall |x| s.contains(x) ==> s.to_multiset().count(x) == 0) by {
                        let x = choose |x| true;
                        if s.contains(x) {
                            assert(m.count(x) == 0);
                            assert(s.to_multiset().count(x) == 0);
                        }
                    }
                    // If s contains no elements, then s.len() == 0.
                    // So we can reason that s is empty.
                    // This implies m is empty.
                    assert(s.len() == 0);
                }
                assert(m.len() == 0) by {
                    // From to_multiset_len, we know s.len() == m.len().
                    // Since s.len() == 0, we get m.len() == 0.
                    assert(s.len() == m.len());
                }
            }
            assert(m.len() == 0);
        }
    }
}

}