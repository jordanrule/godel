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
        s.insert(x).map(f).contains(y) ==> s.map(f).insert(f(x)).contains(y),
{
    if s.insert(x).map(f).contains(y) {
        assert(exists |a: A| s.insert(x).contains(a) && f(a) == y);
        let a = choose |a: A| s.insert(x).contains(a) && f(a) == y;
        assert(s.insert(x).contains(a) && f(a) == y);
        if a == x {
            assert(f(x) == y);
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            assert(s.contains(a));
            assert(exists |b: A| s.contains(b) && f(b) == y);
            assert(s.map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        }
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
