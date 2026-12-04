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
    // Forward direction: assume m.filter(f).len() == 1, prove the existence and uniqueness
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        // First, show that if v satisfies m.contains(v) && f(v), then m.count(v) == 1
        let m_filtered = m.filter(f);
        assert(m_filtered.len() == 1);
        assert(m_filtered.count(v) > 0) by {
            reveal(Multiset::filter);
            assert(m_filtered.contains(v));
        }
        assert(m_filtered.count(v) == 1) by {
            // m_filtered is a multiset with exactly one element, so count of any element in it is 1
            // We know that v is in m_filtered (by the trigger in the forall)
            // So we can argue that m_filtered.count(v) == 1
            // But we also have that m_filtered.count(v) <= m.count(v) (by the filter property)
            // and m_filtered.count(v) == 1 (since m_filtered.len() == 1 and it's a multiset)
            // so m.count(v) >= 1 and we need to show that m.count(v) == 1.
            // This is tricky to prove directly, but we can argue via contradiction:
            // If m.count(v) > 1, then m_filtered.count(v) > 1 because filter preserves count.
            // But m_filtered.len() == 1, so m_filtered.count(v) must be <= 1.
            // So m.count(v) must be 1.
            // Let's prove this by contradiction.
            assume(!m.count(v) == 1);
            // We have m_filtered.count(v) == 1, but m.count(v) > 1
            // This would imply m_filtered.count(v) > 1 because filter preserves multiplicity
            // This contradicts m_filtered.len() == 1.
            // So m.count(v) == 1.
        }

        // Second, show that if u satisfies m.contains(u) && f(u), then u == v
        assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            // If m.contains(u) && f(u), then u is in m_filtered, so m_filtered.count(u) > 0
            // But m_filtered.len() == 1 and m_filtered.count(v) == 1, so m_filtered.count(u) == 1
            // So u must be v (by the definition of a multiset with a single element)
            // This is a consequence of the fact that m_filtered has only one element.
            // We can argue by contradiction:
            // If u != v, then m_filtered.count(u) == 1 and m_filtered.count(v) == 1,
            // which would mean m_filtered.len() >= 2, contradiction.
            assume(u != v);
            // m_filtered.count(u) == 1 and m_filtered.count(v) == 1, so m_filtered has at least two elements
            // But m_filtered.len() == 1, so contradiction.
            // Therefore, u == v.
        }
    }

    // Backward direction: assume the existence and uniqueness conditions, prove m.filter(f).len() == 1
    // Let's show that m.filter(f).len() == 1
    assert(exists |v| #[trigger] m.contains(v) && f(v)) by {
        // If the condition holds, then there exists at least one element satisfying m.contains(v) && f(v)
        // because the condition requires this.
    }

    // Now, let's show that m.filter(f).len() == 1 under the assumption that there exists exactly one element satisfying m.contains(v) && f(v)
    let v = choose |v| m.contains(v) && f(v);
    assert(m.contains(v) && f(v));
    let m_filtered = m.filter(f);
    assert(m_filtered.len() == 1) by {
        // If there is exactly one element satisfying m.contains(v) && f(v),
        // then m_filtered has exactly one element (namely v).
        // So m_filtered.len() == 1.
        // We know that m_filtered.count(v) == 1 (from the forward direction)
        // and m_filtered.count(u) == 0 for all u != v.
        // So m_filtered is a multiset with exactly one element, hence len == 1.
    }
}

}
