use vstd::prelude::*;
fn main() {}
verus! {

proof fn lemma_map_contains<A, B>(s: Set<A>, f: spec_fn(A) -> B, y: B)
    ensures
        s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y,
{
    if s.map(f).contains(y) {
        assert(exists|a: A| #[trigger] s.contains(a) && f(a) == y);
    }
    if exists|a: A| s.contains(a) && f(a) == y {
        let a = choose|a: A| s.contains(a) && f(a) == y;
        assert(s.map(f).contains(f(a)));
        assert(s.map(f).contains(y));
    }
    assert(s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) == y);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)
    by {
        lemma_map_contains(s.insert(x), f, y);
        lemma_map_contains(s, f, y);
        assert forall|a: A| s.insert(x).contains(a) <==> s.contains(a) || a == x by {
            if a == x {
                assert(s.insert(x).contains(a));
            }
        }
        if s.insert(x).map(f).contains(y) {
            let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
            if s.contains(a) {
                assert(exists|a2: A| s.contains(a2) && f(a2) == y);
                assert(s.map(f).contains(y));
            } else {
                assert(a == x);
                assert(y == f(x));
            }
            assert(s.map(f).insert(f(x)).contains(y));
        }
        if s.map(f).insert(f(x)).contains(y) {
            if y == f(x) {
                assert(s.insert(x).contains(x));
                assert(f(x) == y);
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.map(f).contains(y));
                let a = choose|a: A| s.contains(a) && f(a) == y;
                assert(s.insert(x).contains(a) && f(a) == y);
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!