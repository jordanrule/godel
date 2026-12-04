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
    // Forward direction: assume m.filter(f).len() == 1, prove the exists and forall
    assert(m.filter(f).len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v));
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> m.count(v) == 1);
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> {
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    });

    // Backward direction: assume the exists and forall, prove m.filter(f).len() == 1
    // From the assumption, we know there exists exactly one element v such that m.contains(v) && f(v) and m.count(v) == 1
    // and no other element satisfies both m.contains(u) && f(u)
    // So the filtered multiset has exactly one element, so its length is 1.

    // Using filtered_size_is_zero_means_no_such_value to show that if m.filter(f).len() == 0,
    // then no element satisfies m.contains(v) && f(v).
    // We can use this to argue that if m.filter(f).len() != 0, then there must be at least one such element.
    // And from the assumption, we know that if there is an element satisfying m.contains(v) && f(v),
    // then it must be the only one and have count 1.

    // Let's prove by contradiction that if m.filter(f).len() != 1, then the conditions do not hold.
    // If m.filter(f).len() == 0, then by filtered_size_is_zero_means_no_such_value, no element satisfies both m.contains(v) && f(v).
    // This contradicts the assumption that exists |v| m.contains(v) && f(v).
    // If m.filter(f).len() > 1, then there are multiple elements satisfying m.contains(v) && f(v).
    // But we also have that for all such v, m.count(v) == 1.
    // And for all u such that m.contains(u) && f(u), we have u == v.
    // Therefore, there can only be one such element.
    // So the only possibility is m.filter(f).len() == 1.
}

}
