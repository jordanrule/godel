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
    // Forward direction: assume m.filter(f).len() == 1 and prove the ensures condition
    assert(m.filter(f).len() == 1 ==> exists |v| #[trigger] m.contains(v) && f(v));
    assert(forall |v| #[trigger] m.contains(v) && f(v) ==> {
        &&& m.count(v) == 1
        &&& forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v
    });

    // Use the lemma that the size of filtered multiset being 1 implies existence of a unique element
    // with multiplicity 1 in the original multiset that satisfies the predicate.
    broadcast use group_multiset_axioms;

    // Prove the existence part
    let v = choose |v| m.contains(v) && f(v);
    assert(m.contains(v) && f(v));

    // Prove the uniqueness and multiplicity part
    assert(forall |u: V| #[trigger] m.contains(u) && f(u) ==> u == v);
    assert(m.count(v) == 1);

    // Backward direction: assume the ensures condition and prove m.filter(f).len() == 1
    // We know from the ensures condition that there exists exactly one element satisfying f
    // and that element has multiplicity 1 in m.
    // Then, m.filter(f) will have exactly one element with multiplicity 1, so its length is 1.
    // This is a consequence of the definition of filter and the properties of Multiset.

    // Prove that the forward direction holds
    assert(m.filter(f).len() == 1);
}

}
