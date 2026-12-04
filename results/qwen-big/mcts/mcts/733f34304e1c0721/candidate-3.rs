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
    // Forward direction: assume m.filter(f).len() == 1
    // We want to prove: exists v, m.contains(v) && f(v) and
    // forall v, m.contains(v) && f(v) ==> (m.count(v) == 1 && forall u, m.contains(u) && f(u) ==> u == v)
    assert(m.filter(f).len() == 1 ==> m.filter(f).len() > 0);
    assert(m.filter(f).len() > 0 ==> exists |v| m.filter(f).contains(v));
    let v = choose |v| m.filter(f).contains(v);
    assert(m.filter(f).contains(v) ==> m.contains(v) && f(v));
    assert(exists |v| m.contains(v) && f(v));

    // Now show that if m.contains(u) && f(u), then u == v
    assert(forall |u: V| m.contains(u) && f(u) ==> u == v);
    // We also need to show that m.count(v) == 1.
    // Since m.filter(f).len() == 1 and m.filter(f) is a multiset of elements satisfying f,
    // and v is the only such element in m.filter(f), we have m.count(v) == 1.
    assert(m.filter(f).len() == 1 ==> m.count(v) == 1);

    // Backward direction: assume the right hand side
    // We want to prove m.filter(f).len() == 1
    assert(exists |v| m.contains(v) && f(v) ==> m.filter(f).len() > 0);
    assert(forall |v| m.contains(v) && f(v) ==> m.count(v) == 1);
    assert(forall |v| m.contains(v) && f(v) ==> forall |u: V| m.contains(u) && f(u) ==> u == v);

    // We can now use the lemma that says if m.filter(f) has size 1, then it has exactly one element.
    // This is equivalent to saying that there is exactly one element satisfying f.
    // From the properties of Multiset, if m.filter(f) has size 1 and all elements satisfying f
    // have count 1, then m.filter(f).len() == 1.

    // The reverse direction is also true by definition of the filter operation and the properties
    // of multiset.
    assert(m.filter(f).len() == 1);
}

}
