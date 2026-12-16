use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A>(s: Set<A>, t: Set<A>)
    requires
        forall|a: A| s.contains(a) <==> t.contains(a),
    ensures
        s == t,
{
    assert(s =~= t);
}

pub proof fn godel_subgoal_2<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        godel_subgoal_1(s, f, x, y);
    };
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
