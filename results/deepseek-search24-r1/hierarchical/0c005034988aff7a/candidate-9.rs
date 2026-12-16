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

proof fn lemma_set_map_insert_membership<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)) by {
        if s.insert(x).map(f).contains(y) {
            let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
            assert(s.insert(x).contains(a));
            assert(f(a) == y);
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
                assert(s.insert(x).map(f).contains(f(x)));
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.map(f).contains(y));
                let a = choose|a: A| s.contains(a) && f(a) == y;
                assert(s.contains(a));
                assert(s.insert(x).contains(a));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    };
}

proof fn lemma_set_eq_from_membership<A>(s: Set<A>, t: Set<A>)
    requires
        forall|a: A| s.contains(a) <==> t.contains(a),
    ensures
        s == t,
{
    godel_subgoal_0(s, t);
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
    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)) by {
        if s.insert(x).map(f).contains(y) {
            let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
            assert(s.insert(x).contains(a));
            assert(f(a) == y);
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
                assert(s.insert(x).map(f).contains(f(x)));
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.map(f).contains(y));
                let a = choose|a: A| s.contains(a) && f(a) == y;
                assert(s.contains(a));
                assert(s.insert(x).contains(a));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    };
}

proof fn lemma_set_eq_from_membership<A>(s: Set<A>, t: Set<A>)
    requires
        forall|a: A| s.contains(a) <==> t.contains(a),
    ensures
        s == t,
{
    godel_subgoal_0(s, t);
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
    vstd::set_lib::lemma_set_map_insert_commute(s, x, f);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
}

proof fn lemma_set_eq_from_membership<A>(s: Set<A>, t: Set<A>)
    requires
        forall|a: A| s.contains(a) <==> t.contains(a),
    ensures
        s == t,
{
    godel_subgoal_0(s, t);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
proof fn lemma_set_map_insert_membership<A, B>(
    s: Set<A>,
    f: spec_fn(A) -> B,
    x: A,
    y: B,
)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    vstd::set_lib::lemma_set_map_insert_commute(s, x, f);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
}
}

} // verus!
