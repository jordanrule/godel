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
        // If m is empty, then by lemma_multiset_empty_len, m =~= Multiset::empty()
        reveal(Multiset::<V>::empty);
        assert(m =~= Multiset::empty()) by {
            lemma_multiset_empty_len(m);
        };
        // For any value v, the count in an empty multiset is 0
        assert(forall |v| m.count(v) == 0) by {
            assert forall |v| m.count(v) == 0 by {
                // Since m =~= Multiset::empty(), and Multiset::empty().count(v) == 0
                assert(m.count(v) == Multiset::empty().count(v));
                assert(Multiset::empty().count(v) == 0);
            };
        };
    };

    // Backward direction: if forall v, m.count(v) == 0, then m.len() == 0
    assert(
        (forall |v| m.count(v) == 0) ==> (m.len() == 0)
    ) by {
        // We proceed by induction on the structure of the multiset
        // Case base: empty multiset
        if m =~= Multiset::empty() {
            // Then m.len() == 0 directly from lemma_multiset_empty_len
            lemma_multiset_empty_len(m);
            assert(m.len() == 0);
        } else {
            // Inductive case: m has an element x inserted into some smaller multiset
            // So m = m' + {x} for some multiset m'
            let x = choose |x| 0 < m.count(x);
            let m_minus_x = m.remove(x);
            // By the definition of insert, we have m = m_minus_x + {x}
            assert(m == m_minus_x.insert(x));
            // From the hypothesis, m.count(x) == 0
            // But we chose x such that 0 < m.count(x), contradiction
            // Thus, this case cannot happen under the assumption
            // This is a bit tricky, so we instead argue more directly:
            // If all elements have count 0, then there are no elements at all
            assert(m.len() == 0) by {
                // By lemma_multiset_empty_len, m.len() == 0 iff m =~= Multiset::empty()
                // We can show that m must be empty by contradiction:
                // Assume m != Multiset::empty()
                // Then there exists some value x such that m.count(x) > 0
                // But by our assumption, m.count(x) == 0 for all x
                // Hence contradiction
                // Therefore m =~= Multiset::empty()
                reveal(Multiset::<V>::empty);
                assert(m =~= Multiset::empty()) by {
                    assert(forall |v| m.count(v) == 0) by {
                        assert forall |v| m.count(v) == 0 by {
                            // trivially true by assumption
                        };
                    };
                    lemma_multiset_empty_len(m);
                };
                assert(m.len() == 0);
            };
        }
    };
}

}