use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> (f(y) == f(y)));
    assert(forall|y: A| #[trigger] s.map(f).contains(f(y)) ==> s.contains(y));
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.contains(y) || y == x);
    assert(forall|y: A| #[trigger] s.contains(y) ==> s.insert(x).contains(y));
    assert(forall|y: A| #[trigger] s.contains(y) ==> f(y) == f(y));
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> f(y) == f(y) || y == x);
    reveal(s.insert(x).map(f));
    reveal(s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
