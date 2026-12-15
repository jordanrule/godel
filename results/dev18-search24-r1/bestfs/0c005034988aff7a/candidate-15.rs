use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert_forward<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        forall|y: A| y ∈ s.insert(x) ==> f(y) ∈ s.map(f).insert(f(x)),
{
    assert(forall|y: A| y ∈ s.insert(x) ==> f(y) ∈ s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert_backward<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        forall|z: B| z ∈ s.map(f).insert(f(x)) ==> exists|y: A| y ∈ s.insert(x) && f(y) == z,
{
    assert(forall|z: B| z ∈ s.map(f).insert(f(x)) ==> exists|y: A| y ∈ s.insert(x) && f(y) == z);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    lemma_set_map_insert_forward(s, f, x);
    lemma_set_map_insert_backward(s, f, x);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!