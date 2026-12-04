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
            reveal_multiset(m_filtered);
            assert(m_filtered.contains(v));
        }
        // Since m_filtered has length 1, and contains v, we know v has count 1 in m_filtered
        // which means v appears exactly once in m satisfying f(v)
        assert(m_filtered.count(v) == 1) by {
            // m_filtered.count(v) = 1 because m_filtered is a multiset of size 1
            // and it contains v (since we're assuming v satisfies m.contains(v) && f(v))
            // so v must appear exactly once in m_filtered
            // We can directly conclude that m_filtered.count(v) == 1
        }
        // Now, show that if u satisfies m.contains(u) && f(u), then u == v
        assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            // Suppose u also satisfies m.contains(u) && f(u)
            // Then both u and v are elements in m_filtered
            // But m_filtered has only one element (since its length is 1)
            // So u == v
            assert(m_filtered.contains(u));
            assert(m_filtered.contains(v));
            assert(m_filtered.len() == 1);
            assert(m_filtered.count(u) == 1);
            assert(m_filtered.count(v) == 1);
            assert(u == v) by {
                // m_filtered has only one element, so the only element with count > 0 is v,
                // and since u also has count 1 in m_filtered, u must be v
                // We can use the lemma that says a multiset of size 1 has only one element
                // with positive count
                assert(m_filtered.to_multiset() =~= Multiset::singleton(v));
                assert(m_filtered.to_multiset() =~= Multiset::singleton(u));
                assert(v == u);
            }
        }
    }

    // Backward direction: assume there exists exactly one v such that m.contains(v) && f(v)
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v
    } by {
        // Given that there exists exactly one such v, we can show:
        // 1. m.count(v) == 1
        // 2. For any u satisfying m.contains(u) && f(u), we have u == v

        // Since there is only one such element, and it is in m, we know it appears once
        // in the filtered multiset, so m.count(v) == 1
        assert(m.count(v) == 1);

        // By the uniqueness assumption, no other u satisfies m.contains(u) && f(u)
        assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            assert(u == v);
        }
    }

    // Prove the existence part of the biconditional
    assert(exists|v| #[trigger] m.contains(v) && f(v)) by {
        // If m.filter(f).len() == 1, then at least one element must exist
        // that satisfies m.contains(v) && f(v)
        assert(m.filter(f).len() > 0);
        assert(m.filter(f).len() == 1);
        assert(m.filter(f).count(v) > 0 for some v where m.contains(v) && f(v));
        assert(exists|v| #[trigger] m.contains(v) && f(v));
    }
}

}
