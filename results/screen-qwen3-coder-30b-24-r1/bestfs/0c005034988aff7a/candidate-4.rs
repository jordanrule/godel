use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| y ∈ s.insert(x) ==> f(y) ∈ s.insert(x).map(f));
    assert(forall|y: A| y ∈ s.insert(x) ==> f(y) ∈ s.map(f).insert(f(x)));
    assert(forall|y: B| y ∈ s.insert(x).map(f) ==> y ∈ s.map(f).insert(f(x)));
    assert(forall|y: B| y ∈ s.map(f).insert(f(x)) ==> y ∈ s.insert(x).map(f));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
