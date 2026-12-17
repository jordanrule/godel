use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A>(s: Set<A>, x: A, y: A)
    ensures
        s.insert(x).contains(y) <==> (s.contains(y) || y == x),
{
    assert(s.insert(x).contains(y) <==> (s.contains(y) || y == x));
}

proof fn godel_subgoal_1<A, B>(s: Set<A>, f: spec_fn(A) -> B, y: B)
    ensures
        s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y,
{
    assert(s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
