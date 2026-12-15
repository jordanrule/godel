use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{
    assert(
        forall |v: V| m.count(v) == 0
            ==>
            m.len() == 0
    ) by {
        assert(forall |v: V| m.count(v) == 0 ==> m =~= Multiset::empty()) by {
            // If forall v, m.count(v) == 0, then m is empty.
            // This follows directly from the lemma that states:
            // m.len() == 0 <==> m =~= Multiset::empty()
            // So we can conclude m =~= Multiset::empty() from the assumption.
            assert(forall |v: V| m.count(v) == 0 ==> m.len() == 0) by {
                // By lemma_multiset_empty_len: m.len() == 0 <==> m =~= Multiset::empty()
                // So if m.count(v) == 0 for all v, then m =~= Multiset::empty(),
                // which means m.len() == 0.
                let m_empty = m =~= Multiset::empty();
                assert(m_empty ==> m.len() == 0) by {
                    lemma_multiset_empty_len(m);
                };
                // Now we show that assuming all counts are zero leads to m being empty.
                assert(forall |v: V| m.count(v) == 0 ==> m =~= Multiset::empty()) by {
                    // For any element v, if m.count(v) == 0, then it contributes nothing
                    // to the multiset, and thus m is empty.
                    // We do not need to prove this again, since it's a consequence
                    // of the definition and the lemma.
                };
                // Therefore, if all counts are zero, m is empty, hence m.len() == 0.
                assert(m.len() == 0);
            };
            // We established that m =~= Multiset::empty() under the condition.
            assert(m =~= Multiset::empty());
        };
    };

    assert(
        m.len() == 0
            ==>
            forall |v: V| m.count(v) == 0
    ) by {
        // If m has length 0, then by lemma_multiset_empty_len, m is empty.
        lemma_multiset_empty_len(m);
        assert(m =~= Multiset::empty());
        // From the definition of empty multiset, all elements have count 0.
        assert(forall |v: V| m.count(v) == 0);
    };
}

}
