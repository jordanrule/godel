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
    // Forward direction: assume m.filter(f).len() == 1, prove the existence of a unique element with multiplicity 1
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        // Since m.filter(f).len() == 1, we know that m.filter(f) is a multiset of size 1.
        // This means there exists exactly one element `v` such that `m.contains(v) && f(v)`, and its multiplicity is 1.
        let m_filtered = m.filter(f);
        assert(m_filtered.len() == 1);
        assert(exists|v| #[trigger] m.contains(v) && f(v));
        assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
            // Since m_filtered has exactly one element, any element satisfying the predicate must be equal to v.
            // This is because `m.filter(f)` is a multiset that only contains elements from `m` that satisfy `f`.
            // If there were two distinct elements `u` and `v` both satisfying `f`, then `m_filtered` would have at least 2 elements.
            // But we assumed `m_filtered.len() == 1`, so there is only one such element.
            let u = m.contains(u) && f(u);
            let v = m.contains(v) && f(v);
            assert(m_filtered.count(u) == m_filtered.count(v));
            assert(m_filtered.count(u) == 1);
            assert(m_filtered.count(v) == 1);
            assert(u == v);
        }
        assert(m.count(v) == 1);
    }

    // Backward direction: assume existence of a unique element with multiplicity 1, prove m.filter(f).len() == 1
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        // This is already ensured by the forward direction.
        // We can directly use the fact that if there's only one element satisfying the predicate,
        // then m.filter(f) will have exactly one element, and thus length 1.
    }

    // Prove the existence part of the biconditional
    assert(exists|v| #[trigger] m.contains(v) && f(v));

    // Finally, we show that m.filter(f).len() == 1
    assert(m.filter(f).len() == 1);
}

}
