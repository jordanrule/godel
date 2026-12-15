use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_map_contains<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    reveal(Set::map);
    assert(s.insert(x).map(f).contains(y) ==> exists|z: A| z in s.insert(x) && f(z) == y);
    assert(s.insert(x).map(f).contains(y) ==> exists|z: A| z in s || z == x && f(z) == y);
    if s.contains(x) {
        assert(s.map(f).contains(y));
        assert(s.map(f).insert(f(x)).contains(y));
    } else {
        assert(f(x) == y ==> s.map(f).insert(f(x)).contains(y));
        assert(f(x) != y ==> s.map(f).contains(y) ==> s.map(f).insert(f(x)).contains(y));
    }

    assert(s.map(f).insert(f(x)).contains(y) ==> y == f(x) || s.map(f).contains(y));
    if y == f(x) {
        assert(s.insert(x).map(f).contains(y));
    } else {
        assert(s.map(f).contains(y) ==> s.insert(x).map(f).contains(y));
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        lemma_map_contains(s, f, x, y);
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        lemma_map_contains(s, f, x, y);
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
