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
    // Forward direction: assume m.filter(f).len() == 1 and prove the existence and uniqueness
    assert forall|v| #[trigger] m.contains(v) && f(v) implies #[trigger] m.count(v) == 1 by {
        // If v is in m and satisfies f, then it must be in the filtered multiset.
        // Since the filtered multiset has length 1, and v appears with some count,
        // it must appear exactly once (because if it appeared more than once, 
        // the filtered multiset would have length > 1).
        let filtered = m.filter(f);
        assert(filtered.len() == 1);
        assert(filtered.contains(v));
        assert(filtered.count(v) == 1);
        assert(m.count(v) >= filtered.count(v));
        assert(m.count(v) == filtered.count(v));
        assert(m.count(v) == 1);
    };

    // Backward direction: assume the existence and uniqueness conditions and prove m.filter(f).len() == 1
    assert forall|u: V| #[trigger] m.contains(u) && f(u) implies u == choose|v| #[trigger] m.contains(v) && f(v) by {
        let v = choose|v| #[trigger] m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.contains(u) && f(u));
        assert(u == v);
    };

    let v = choose|v| #[trigger] m.contains(v) && f(v);
    assert(m.contains(v) && f(v));
    let filtered = m.filter(f);
    assert(filtered.len() == 1);
}

}
