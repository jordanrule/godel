use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert(s.insert(x).map(f).contains(y) <==>
        (exists|a: A| s.insert(x).contains(a) && f(a) == y));
    assert(s.map(f).contains(y) <==>
        (exists|a: A| s.contains(a) && f(a) == y));
    assert(s.map(f).insert(f(x)).contains(y) <==>
        (s.map(f).contains(y) || y == f(x)));

    assert(s.insert(x).map(f).contains(y) ==> s.map(f).insert(f(x)).contains(y)) by {
        assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
        let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
        assert(s.insert(x).contains(a) && f(a) == y);
        if a == x {
            assert(y == f(x));
            assert(s.map(f).insert(f(x)).contains(f(x)));
        } else {
            assert(s.contains(a));
            assert(s.map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        }
    };

    assert(s.map(f).insert(f(x)).contains(y) ==> s.insert(x).map(f).contains(y)) by {
        assert(s.map(f).contains(y) || y == f(x));
        if s.map(f).contains(y) {
            assert(exists|a: A| s.contains(a) && f(a) == y);
            let a = choose|a: A| s.contains(a) && f(a) == y;
            assert(s.contains(a) && f(a) == y);
            assert(s.insert(x).contains(a));
            assert(s.insert(x).map(f).contains(y));
        } else {
            assert(y == f(x));
            assert(s.insert(x).contains(x));
            assert(s.insert(x).map(f).contains(y));
        }
    };

    assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
