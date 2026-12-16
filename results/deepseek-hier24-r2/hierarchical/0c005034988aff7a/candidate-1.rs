use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert(s.insert(x).map(f).contains(y) <==>
        (exists|a: A| (a == x || s.contains(a)) && f(a) == y));
    assert(s.map(f).insert(f(x)).contains(y) <==>
        (y == f(x) || exists|a: A| s.contains(a) && f(a) == y));

    if y == f(x) {
        assert(exists|a: A| (a == x || s.contains(a)) && f(a) == y) by {
            assert((x == x || s.contains(x)) && f(x) == y);
        };
    } else {
        assert((exists|a: A| (a == x || s.contains(a)) && f(a) == y)
            <==> (exists|a: A| s.contains(a) && f(a) == y)) by {
            assert forall|a: A| ((a == x || s.contains(a)) && f(a) == y)
                implies (s.contains(a) && f(a) == y) by {
                if a == x {
                    assert(f(x) == y);
                }
            };
            assert forall|a: A| (s.contains(a) && f(a) == y)
                implies ((a == x || s.contains(a)) && f(a) == y) by {
            };
        };
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
