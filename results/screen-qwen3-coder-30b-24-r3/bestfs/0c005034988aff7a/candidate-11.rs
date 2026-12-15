use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| y != x ==> f(y) == f(y));
    assert(forall|y: A| y != x ==> s.contains(y) <==> s.insert(x).contains(y));
    assert(forall|y: A| y != x ==> s.contains(y) <==> s.map(f).contains(f(y)));
    assert(forall|y: A| y != x ==> s.insert(x).contains(y) <==> s.map(f).contains(f(y)));
    assert(forall|y: A| s.insert(x).contains(y) <==> s.map(f).contains(f(y)) || y == x && s.insert(x).contains(x));
    assert(forall|y: A| s.contains(y) <==> s.map(f).contains(f(y)) || y == x && s.contains(x));
    assert(forall|y: A| s.insert(x).contains(y) <==> s.map(f).contains(f(y)) || y == x && s.contains(x));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
