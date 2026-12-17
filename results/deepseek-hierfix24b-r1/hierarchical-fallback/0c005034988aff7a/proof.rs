use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    if s.insert(x).map(f).contains(y) {
        assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
        let a: A = choose|a: A| s.insert(x).contains(a) && f(a) == y;
        if a == x {
            assert(f(a) == y);
            assert(y == f(x));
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
            assert(exists|a: A| s.contains(a) && f(a) == y);
            let a: A = choose|a: A| s.contains(a) && f(a) == y;
            assert(s.insert(x).contains(a));
            assert(s.insert(x).map(f).contains(y));
        }
    }
}

proof fn godel_subgoal_1<T>(s: Set<T>, t: Set<T>)
    requires
        forall|y: T| s.contains(y) <==> t.contains(y),
    ensures
        s == t,
{
    assert(s =~= t);
}

proof fn lemma_set_map_insert_membership<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    godel_subgoal_0(s, f, x, y);
}

proof fn lemma_set_eq_from_membership<T>(s: Set<T>, t: Set<T>)
    requires
        forall|y: T| s.contains(y) <==> t.contains(y),
    ensures
        s == t,
{
    godel_subgoal_1(s, t);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        lemma_set_map_insert_membership(s, f, x, y);
    }
    lemma_set_eq_from_membership(s.insert(x).map(f), s.map(f).insert(f(x)));
}

} // verus!
