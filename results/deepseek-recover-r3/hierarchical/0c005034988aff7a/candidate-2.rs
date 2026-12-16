use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        (s.insert(x).map(f)).contains(y) <==> (s.map(f).insert(f(x))).contains(y),
{
    assert((s.insert(x).map(f)).contains(y) <==>
        (exists |a: A| #[trigger] f(a) == y && (s.contains(a) || a == x)));
    assert((s.map(f).insert(f(x))).contains(y) <==>
        ((exists |a: A| #[trigger] f(a) == y && s.contains(a)) || y == f(x)));
    assert((exists |a: A| #[trigger] f(a) == y && (s.contains(a) || a == x)) <==>
        ((exists |a: A| #[trigger] f(a) == y && s.contains(a)) || y == f(x)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
