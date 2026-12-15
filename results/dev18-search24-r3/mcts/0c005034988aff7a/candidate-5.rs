use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.map(f).insert(f(x)).contains(f(y)));
    assert(forall|z: B| #[trigger] s.map(f).insert(f(x)).contains(z) ==> s.insert(x).map(f).contains(z));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
