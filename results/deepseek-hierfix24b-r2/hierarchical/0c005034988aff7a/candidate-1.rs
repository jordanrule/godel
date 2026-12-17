use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, y: B)
    ensures
        s.map(f).contains(y) <==> (exists|x: A| s.contains(x) && f(x) == y),
{
    assert(s.map(f).contains(y) <==> (exists|x: A| s.contains(x) && f(x) == y));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
