use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(s.insert(x).map(f));
    reveal(s.map(f).insert(f(x)));
    assert(forall|y: A| y ∈ s.insert(x) ==> f(y) ∈ s.map(f).insert(f(x)));
    assert(forall|z: B| z ∈ s.map(f).insert(f(x)) ==> exists|y: A| y ∈ s.insert(x) && f(y) == z);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
