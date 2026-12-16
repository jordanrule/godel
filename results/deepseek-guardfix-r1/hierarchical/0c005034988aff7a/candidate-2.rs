use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A>(a: Set<A>, b: Set<A>)
    requires
        a =~= b,
    ensures
        a == b,
{
    assert(a =~= b);
    assert(a == b);
}

pub proof fn godel_subgoal_1<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    vstd::set_lib::lemma_set_map_insert_commute(s, x, f);
    vstd::set_lib::lemma_set_ext_eq_to_eq(
        s.insert(x).map(f),
        s.map(f).insert(f(x)),
    );
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
