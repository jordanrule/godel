use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
assert forall|y: B|
    s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)
by {
    assert(s.insert(x).map(f).contains(y) <==> exists|a: A| s.insert(x).contains(a) && f(a) == y);
    assert(s.map(f).insert(f(x)).contains(y) <==> y == f(x) || s.map(f).contains(y));
    assert(s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y);

    if s.insert(x).map(f).contains(y) {
        assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
        let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
        assert(s.insert(x).contains(a) && f(a) == y);
        assert(s.insert(x).contains(a) <==> a == x || s.contains(a));
        if a == x {
            assert(y == f(x));
        } else {
            assert(s.contains(a));
            assert(exists|a: A| s.contains(a) && f(a) == y);
            assert(s.map(f).contains(y));
        }
        assert(s.map(f).insert(f(x)).contains(y));
    }

    if s.map(f).insert(f(x)).contains(y) {
        if y == f(x) {
            assert(s.insert(x).contains(x));
            assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
            assert(s.insert(x).map(f).contains(y));
        } else {
            assert(s.map(f).contains(y));
            assert(exists|a: A| s.contains(a) && f(a) == y);
            let a = choose|a: A| s.contains(a) && f(a) == y;
            assert(s.contains(a) && f(a) == y);
            assert(s.insert(x).contains(a));
            assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
            assert(s.insert(x).map(f).contains(y));
        }
    }
};
assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

} // verus!
