use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, y: B)
    ensures
        s.map(f).contains(y) <==> (exists|x: A| s.contains(x) && f(x) == y),
{
    assert(s.map(f).contains(y) <==> (exists|x: A| s.contains(x) && f(x) == y));
}

pub proof fn godel_subgoal_1<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    godel_subgoal_0(s.insert(x), f, y);
    godel_subgoal_0(s, f, y);

    assert(s.insert(x).map(f).contains(y) <==> (exists|a: A| s.insert(x).contains(a) && f(a) == y));
    assert(s.map(f).insert(f(x)).contains(y) <==> (s.map(f).contains(y) || f(x) == y));
    assert(s.map(f).contains(y) <==> (exists|a: A| s.contains(a) && f(a) == y));

    assert((exists|a: A| s.insert(x).contains(a) && f(a) == y) <==> ((exists|a: A| s.contains(a) && f(a) == y) || f(x) == y)) by {
        if (exists|a: A| s.insert(x).contains(a) && f(a) == y) {
            let a: A = choose|a: A| s.insert(x).contains(a) && f(a) == y;
            assert(s.insert(x).contains(a) && f(a) == y);
            assert(s.contains(a) || a == x);
            if s.contains(a) {
                assert(exists|b: A| s.contains(b) && f(b) == y);
            } else {
                assert(a == x);
                assert(f(x) == y);
            }
        }
        if ((exists|a: A| s.contains(a) && f(a) == y) || f(x) == y) {
            if (exists|a: A| s.contains(a) && f(a) == y) {
                let a: A = choose|a: A| s.contains(a) && f(a) == y;
                assert(s.contains(a) && f(a) == y);
                assert(s.insert(x).contains(a));
                assert(exists|b: A| s.insert(x).contains(b) && f(b) == y);
            } else {
                assert(f(x) == y);
                assert(s.insert(x).contains(x));
                assert(exists|b: A| s.insert(x).contains(b) && f(b) == y);
            }
        }
    };

    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
}

pub proof fn godel_subgoal_2<A>(s: Set<A>, t: Set<A>)
    requires
        forall|y: A| s.contains(y) <==> t.contains(y),
    ensures
        s == t,
{
    assert forall|y: A| s.contains(y) <==> t.contains(y) by {
        assert(s.contains(y) <==> t.contains(y));
    };
    assert(s =~= t);
}

pub proof fn lemma_set_map_insert_contains<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    godel_subgoal_1(s, f, x, y);
}

pub proof fn lemma_set_eq_from_contains<A>(s: Set<A>, t: Set<A>)
    requires
        forall|y: A| s.contains(y) <==> t.contains(y),
    ensures
        s == t,
{
    godel_subgoal_2(s, t);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        lemma_set_map_insert_contains(s, f, x, y);
    };
    lemma_set_eq_from_contains(s.insert(x).map(f), s.map(f).insert(f(x)));
}

} // verus!
