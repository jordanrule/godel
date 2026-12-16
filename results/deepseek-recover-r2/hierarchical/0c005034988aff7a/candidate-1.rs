use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        y in s.insert(x).map(f) <==> y in s.map(f).insert(f(x)),
{
    if y in s.insert(x).map(f) {
        let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
        assert(s.insert(x).contains(a) && f(a) == y);
        if a == x {
            assert(y == f(x));
            assert(y in s.map(f).insert(f(x)));
        } else {
            assert(s.contains(a));
            assert(y in s.map(f));
            assert(y in s.map(f).insert(f(x)));
        }
    }
    if y in s.map(f).insert(f(x)) {
        if y == f(x) {
            assert(s.insert(x).contains(x));
            assert(y in s.insert(x).map(f));
        } else {
            assert(y in s.map(f));
            let a = choose|a: A| s.contains(a) && f(a) == y;
            assert(s.contains(a) && f(a) == y);
            assert(s.insert(x).contains(a));
            assert(y in s.insert(x).map(f));
        }
    }
    assert(y in s.insert(x).map(f) <==> y in s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
