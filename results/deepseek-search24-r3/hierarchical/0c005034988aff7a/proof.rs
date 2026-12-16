use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert(s.insert(x).map(f).contains(y) <==>
        (exists|a: A| s.insert(x).contains(a) && f(a) == y));
    assert(s.map(f).contains(y) <==>
        (exists|a: A| s.contains(a) && f(a) == y));
    assert(s.map(f).insert(f(x)).contains(y) <==>
        (y == f(x) || s.map(f).contains(y)));

    if s.insert(x).map(f).contains(y) {
        let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
        assert(s.insert(x).contains(a) && f(a) == y);
        if a == x {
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
            let a = choose|a: A| s.contains(a) && f(a) == y;
            assert(s.contains(a) && f(a) == y);
            assert(s.insert(x).contains(a));
            assert(s.insert(x).map(f).contains(y));
        }
    }

    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
}

pub proof fn godel_subgoal_1<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
)
    requires
        forall|y: B|
            s.insert(x).map(f).contains(y)
                <==> s.map(f).insert(f(x)).contains(y),
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y)
    by {
        assert(
            s.insert(x).map(f).contains(y)
                <==> s.map(f).insert(f(x)).contains(y)
        );
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

proof fn lemma_set_map_insert_member<A, B>(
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

proof fn lemma_set_map_insert_eq<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y)
    by {
        lemma_set_map_insert_member(s, f, x, y);
    };
    godel_subgoal_1(s, f, x);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y)
    by {
        lemma_set_map_insert_member(s, f, x, y);
    };
    lemma_set_map_insert_eq(s, f, x);
}

} // verus!
