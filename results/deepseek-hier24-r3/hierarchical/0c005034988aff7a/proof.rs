use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) =~= s.map(f).insert(f(x)),
{
    assert forall |y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)
    by {
        if s.insert(x).map(f).contains(y) {
            assert(exists |a: A| s.insert(x).contains(a) && f(a) == y);
            let a = choose |a: A| s.insert(x).contains(a) && f(a) == y;
            if a == x {
                assert(f(x) == y);
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(s.contains(a));
                assert(s.map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            }
        }
        if s.map(f).insert(f(x)).contains(y) {
            if y == f(x) {
                assert(s.insert(x).contains(x));
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.map(f).contains(y));
                assert(exists |a: A| s.contains(a) && f(a) == y);
                let a = choose |a: A| s.contains(a) && f(a) == y;
                assert(s.insert(x).contains(a));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

proof fn godel_subgoal_1<A>(s: Set<A>, t: Set<A>)
    requires
        s =~= t,
    ensures
        s == t,
{
}

proof fn lemma_set_map_insert_ext<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) =~= s.map(f).insert(f(x)),
{
    godel_subgoal_0(s, f, x);
}

proof fn lemma_set_eq_from_ext<A>(s: Set<A>, t: Set<A>)
    requires
        s =~= t,
    ensures
        s == t,
{
    godel_subgoal_1(s, t);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    lemma_set_map_insert_ext(s, f, x);
    lemma_set_eq_from_ext(s.insert(x).map(f), s.map(f).insert(f(x)));
}

} // verus!
