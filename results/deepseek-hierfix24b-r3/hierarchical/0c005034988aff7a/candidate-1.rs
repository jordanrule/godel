use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A>(s: Set<A>, x: A, y: A)
    ensures
        s.insert(x).contains(y) <==> (s.contains(y) || y == x),
{
    assert(s.insert(x).contains(y) <==> (s.contains(y) || y == x));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
