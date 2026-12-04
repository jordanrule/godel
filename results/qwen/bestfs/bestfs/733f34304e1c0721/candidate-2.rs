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
    let m_f = m.filter(f);
    
    // Forward direction: assume (m.filter(f).len() == 1)
    // Show: exists v. m.contains(v) && f(v) and forall v. m.contains(v) && f(v) ==> m.count(v) == 1 and forall u. m.contains(u) && f(u) ==> u == v
    
    assert(m_f.len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v));
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> m.count(v) == 1);
    assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);

    // Reverse direction: assume the existence and uniqueness condition
    // Show: m.filter(f).len() == 1
    
    // Case analysis: if there's no such value, then filter is empty, so len == 0
    // If there is such a value, then by uniqueness and count=1, filter has exactly one element
    
    let v = choose |v| #[trigger] m.contains(v) && f(v);
    assert(m.contains(v) && f(v));
    assert(m.count(v) == 1);
    assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);
    
    // Now, since m.filter(f) contains exactly one element (v) with count 1,
    // and no other elements satisfy f, we conclude that m.filter(f) has length 1.
    
    let m_f = m.filter(f);
    assert(m_f.len() == 1) by {
        // We know that m_f is a multiset that contains only v with multiplicity 1.
        // Therefore, m_f is equivalent to Multiset::singleton(v).
        // The length of Multiset::singleton(v) is 1.
        let singleton_m = Multiset::singleton(v);
        assert(m_f =~= singleton_m);
        assert(singleton_m.len() == 1);
        assert(m_f.len() == singleton_m.len());
    }
}

}
