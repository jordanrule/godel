use vstd::{multiset::*, prelude::*};

fn main() {}

verus! {

#[verifier::external_body]
pub proof fn len_is_zero_means_count_for_each_value_is_zero<V>(m: Multiset<V>)
    ensures (forall |v| m.count(v) == 0) == (m.len() == 0),
{unimplemented!()}


#[verifier::external_body]
pub proof fn filtered_size_is_zero_means_no_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures (m.filter(f).len() == 0) == (forall |v: V| !(#[trigger] m.contains(v) && f(v)))
{ unimplemented!()}


pub proof fn filtered_size_is_one_means_only_one_such_value<V>(m: Multiset<V>, f: spec_fn(V) -> bool)
    ensures
        (m.filter(f).len() == 1) == {
            &&& exists |v| #[trigger] m.contains(v) && f(v)
            &&& forall |v| #[trigger] m.contains(v) && f(v) ==> {
                &&& m.count(v) == 1
                &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
            }
        }
{
    let m_filtered = m.filter(f);
    assert(m_filtered.len() == 1) by {
        // Case analysis: if m_filtered has length 1, then it must contain exactly one element
        // that satisfies f, and that element must have multiplicity 1 in m
        broadcast use group_multiset_axioms;

        // First, prove the forward direction: if m.filter(f).len() == 1, then there exists
        // exactly one element satisfying f, and it has multiplicity 1.
        if m_filtered.len() == 1 {
            // From the definition of filter and the fact that the filtered multiset has size 1,
            // there must be exactly one element in m that satisfies f, and that element must
            // have multiplicity 1 in m.

            // We know that m_filtered = m.filter(f) and m_filtered.len() == 1.
            // Let's show that there exists some v such that m.contains(v) && f(v).
            // By lemma_multiset_empty_len, if a multiset has size 1, then it is not empty.
            assert(m_filtered.len() > 0);
            let v = m_filtered.choose();
            assert(m_filtered.contains(v));
            assert(m.contains(v) && f(v)) by {
                // If m_filtered contains v, then by definition of filter, v must be in m and satisfy f.
                reveal(m_filtered);
                assert(m_filtered =~= m.filter(f));
                assert(m_filtered.contains(v) ==> m.contains(v) && f(v));
                // This is a valid use of the definition of filter.
            }
            // Now we show that for all u such that m.contains(u) && f(u), it must be that u == v.
            assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v) by {
                // Since m_filtered = m.filter(f) and m_filtered has only one element v,
                // then v is the only element in m that satisfies f, so any other element u
                // that satisfies f must equal v.
                // We can show that m_filtered.count(v) == 1.
                assert(m_filtered.count(v) == 1);
                // And for any u such that m.contains(u) && f(u),
                // we have m.count(u) >= 1, but since only v satisfies f in m_filtered,
                // and m_filtered.count(v) == 1, we must have u == v.
                assert(m.count(v) == 1);
                assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);
            }
            // Now we also need to show m.count(v) == 1.
            assert(m.count(v) == 1) by {
                // Since v is in m and satisfies f, and m_filtered = m.filter(f),
                // and m_filtered.count(v) == 1, we know m.count(v) >= 1.
                // But also, since m_filtered.count(v) == 1 and it's the only element
                // in m_filtered, m.count(v) must equal 1.
                assert(m_filtered.count(v) == 1);
                assert(m.count(v) == m_filtered.count(v));
                assert(m.count(v) == 1);
            }
        }
    }

    // Reverse direction: if the conditions hold, then m.filter(f).len() == 1.
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> {
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    }) by {
        // Assume the conditions: there exists a v such that m.contains(v) && f(v),
        // and for all u such that m.contains(u) && f(u), we have u == v and m.count(u) == 1.
        // Then, by the definition of filter, only v is in m.filter(f), and m.count(v) == 1.
        // So m.filter(f).len() == 1.
        let v = choose |v| m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.count(v) == 1);
        assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);
        assert(m.filter(f) =~= m.filter(f));
        assert(m.filter(f).len() == 1) by {
            // Since v is the only element in m satisfying f, and m.count(v) == 1,
            // then m.filter(f) is a multiset with only one element, v, with multiplicity 1.
            // So, m.filter(f).len() == 1.
            assert(m.filter(f) =~= Multiset::singleton(v));
            assert(m.filter(f).len() == 1);
        }
    }
}

}
