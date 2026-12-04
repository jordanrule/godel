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
    broadcast use group_multiset_axioms;

    // Forward direction: if m.filter(f).len() == 1, then there exists a unique element
    // with multiplicity 1 in the filtered multiset
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } by {
        if m.filter(f).len() == 1 {
            // Since m.filter(f) has length 1, it must contain exactly one element
            // with multiplicity 1.
            assert(m.filter(f).len() == 1 ==> exists|v| m.contains(v) && f(v) && m.count(v) == 1);
            let v = choose|v| m.contains(v) && f(v) && m.count(v) == 1;
            assert(m.count(v) == 1);
            assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
                assert(m.filter(f).len() == 1);
                assert(m.filter(f).count(v) == 1);
                assert(m.filter(f).count(u) == 0);
                assert(m.count(u) == 0 || !f(u));
                assert(m.contains(u) && f(u) ==> m.count(u) == 1);
                assert(m.contains(u) && f(u) ==> u == v);
            }
        }
    }

    // Reverse direction: if there exists a unique element with multiplicity 1 in the
    // filtered multiset, then m.filter(f).len() == 1
    assert forall|v| #[trigger] m.contains(v) && f(v) implies {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    } implies (m.filter(f).len() == 1) by {
        if exists|v| m.contains(v) && f(v) && m.count(v) == 1 {
            let v = choose|v| m.contains(v) && f(v) && m.count(v) == 1;
            assert(m.count(v) == 1);
            assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == v by {
                assert(m.contains(u) && f(u) ==> m.count(u) == 1);
                assert(m.contains(u) && f(u) ==> u == v);
            }
            // Since there is exactly one element satisfying the predicate with count 1,
            // the filtered multiset must have length 1.
            assert(m.filter(f).len() == 1);
        }
    }

    // Now we prove the forward direction:
    // If m.filter(f).len() == 1, then there exists an element satisfying the predicate
    // and it's the only one.
    assert(m.filter(f).len() == 1 ==> exists|v| m.contains(v) && f(v));
    assert(m.filter(f).len() == 1 ==> forall|v| #[trigger] m.contains(v) && f(v) ==> {
        &&& m.count(v) == 1
        &&& forall|u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    });
}

}
