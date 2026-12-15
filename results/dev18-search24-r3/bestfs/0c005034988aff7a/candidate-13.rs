use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        reveal(Set::map);
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y);
        assert(s.map(f).insert(f(x)).contains(y) <==> y == f(x) || s.map(f).contains(y));
        if s.contains(x) {
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s && f(z) == y);
            assert(s.map(f).contains(y) <==> exists|z: A| z in s && f(z) == y);
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y));
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
        } else {
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s && f(z) == y || z == x && f(z) == y);
            assert(s.map(f).contains(y) <==> exists|z: A| z in s && f(z) == y);
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || f(x) == y);
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
