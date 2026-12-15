use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| s.insert(x).contains(y) <==> s.contains(y) || y == x);
    assert(forall|y: A| s.map(f).contains(f(y)) <==> s.contains(y));
    assert(forall|y: A| s.insert(x).map(f).contains(f(y)) <==> (s.contains(y) || y == x));
    assert(forall|z: B| s.map(f).insert(f(x)).contains(z) <==> (s.map(f).contains(z) || z == f(x)));
    assert(forall|z: B| s.insert(x).map(f).contains(z) <==> s.map(f).insert(f(x)).contains(z));
    reveal(s.insert(x).map(f));
    reveal(s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
