use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert(s.insert(x).map(f).contains(y) <==> (exists|a: A| s.insert(x).contains(a) && f(a) == y));
    assert(s.map(f).contains(y) <==> (exists|a: A| s.contains(a) && f(a) == y));
    if y == f(x) {
        assert(s.insert(x).contains(x));
        assert(exists|a: A| s.insert(x).contains(a) && f(a) == y) by {
            assert(s.insert(x).contains(x) && f(x) == y);
        };
        assert(s.insert(x).map(f).contains(y));
        assert(s.map(f).insert(f(x)).contains(y));
    } else {
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y)) by {
            if s.insert(x).map(f).contains(y) {
                let a: A = choose|a: A| s.insert(x).contains(a) && f(a) == y;
                assert(s.insert(x).contains(a) && f(a) == y);
                assert(a != x) by {
                    if a == x {
                        assert(f(x) == y);
                    }
                };
                assert(s.contains(a));
                assert(exists|b: A| s.contains(b) && f(b) == y) by {
                    assert(s.contains(a) && f(a) == y);
                };
                assert(s.map(f).contains(y));
            }
            if s.map(f).contains(y) {
                let a: A = choose|a: A| s.contains(a) && f(a) == y;
                assert(s.contains(a) && f(a) == y);
                assert(s.insert(x).contains(a));
                assert(exists|b: A| s.insert(x).contains(b) && f(b) == y) by {
                    assert(s.insert(x).contains(a) && f(a) == y);
                };
                assert(s.insert(x).map(f).contains(y));
            }
        };
        assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y)) by {
            assert(s.map(f).insert(f(x)).contains(y) <==> (y == f(x) || s.map(f).contains(y)));
            assert(y != f(x));
        };
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
