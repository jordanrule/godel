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
    
    // Forward direction: assume (m.filter(f).len() == 1)
    // Show that there exists exactly one element satisfying f, and its count is 1
    assert(m_filtered.len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v));
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> m.count(v) == 1);
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);

    // Backward direction: assume the existence and uniqueness condition
    // Show that m.filter(f).len() == 1
    if exists |v| #[trigger] m.contains(v) && f(v) {
        let v = choose |v| #[trigger] m.contains(v) && f(v);
        assert(m.contains(v) && f(v));
        assert(m.count(v) == 1);
        assert(m_filtered.len() == 1);
    } else {
        // If there is no such value, then m_filtered is empty, so len == 0
        assert(m_filtered.len() == 0);
    }
}

}
