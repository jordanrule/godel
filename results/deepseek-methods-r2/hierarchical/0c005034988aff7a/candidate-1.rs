use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    requires true
    ensures
        forall|y: B|
            #[trigger] s.insert(x).map(f).contains(y)
                <==> s.map(f).insert(f(x)).contains(y),
{
    vstd::set_lib::lemma_set_map_insert_commute(s, x, f);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert forall|y: B|
        #[trigger] s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y)
    by {
        assert(s.insert(x).map(f).contains(y) == s.map(f).insert(f(x)).contains(y));
    };
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
