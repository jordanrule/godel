use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A>(s: Set<A>, x: A, y: A)
    ensures
        s.insert(x).contains(y) <==> (s.contains(y) || y == x),
{
    assert(s.insert(x).contains(y) <==> (s.contains(y) || y == x));
}

proof fn godel_subgoal_1<A, B>(s: Set<A>, f: spec_fn(A) -> B, y: B)
    ensures
        s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y,
{
    assert(s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y);
}

proof fn godel_subgoal_2<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    godel_subgoal_1(s.insert(x), f, y);
    godel_subgoal_1(s, f, y);
    godel_subgoal_0(s.map(f), f(x), y);

    assert(
        (exists|a: A| s.insert(x).contains(a) && f(a) == y)
        <==> ((exists|a: A| s.contains(a) && f(a) == y) || y == f(x))
    ) by {
        if exists|a: A| s.insert(x).contains(a) && f(a) == y {
            let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
            godel_subgoal_0(s, x, a);
            if s.contains(a) {
                assert(s.contains(a) && f(a) == y);
                assert(exists|a: A| s.contains(a) && f(a) == y);
            } else {
                assert(a == x);
                assert(f(x) == y);
                assert(y == f(x));
            }
        }
        if (exists|a: A| s.contains(a) && f(a) == y) || y == f(x) {
            if exists|a: A| s.contains(a) && f(a) == y {
                let a = choose|a: A| s.contains(a) && f(a) == y;
                godel_subgoal_0(s, x, a);
                assert(s.insert(x).contains(a));
                assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
            } else {
                assert(y == f(x));
                godel_subgoal_0(s, x, x);
                assert(s.insert(x).contains(x));
                assert(f(x) == y);
                assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
            }
        }
    }

    assert(s.insert(x).map(f).contains(y)
        <==> (exists|a: A| s.insert(x).contains(a) && f(a) == y));
    assert(s.map(f).insert(f(x)).contains(y)
        <==> (s.map(f).contains(y) || y == f(x)));
    assert(s.map(f).contains(y)
        <==> (exists|a: A| s.contains(a) && f(a) == y));
    assert(s.insert(x).map(f).contains(y)
        <==> s.map(f).insert(f(x)).contains(y));
}

proof fn lemma_set_map_insert_contains<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    godel_subgoal_2(s, f, x, y);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)
    by {
        lemma_set_map_insert_contains(s, f, x, y);
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
