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
        #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    s.lemma_set_map_insert_commute(x, f);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
}

proof fn godel_subgoal_1<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    s.lemma_set_map_insert_commute(x, f);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    godel_subgoal_1(s, f, x);

}

} // verus!
