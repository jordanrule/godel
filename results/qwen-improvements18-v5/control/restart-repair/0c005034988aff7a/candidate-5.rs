use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| s.insert(x).contains(z) && f(z) == y);
        assert forall|z: A| s.insert(x).contains(z) <==> s.contains(z) || z == x by {
            assert(s.insert(x).contains(z) <==> s.contains(z) || z == x);
        }
        assert(forall|z: A| s.contains(z) || z == x ==> exists|z2: A| s.contains(z2) && f(z2) == y || z == x && f(x) == y);
        assert(exists|z: A| s.contains(z) && f(z) == y || z == x && f(x) == y <==> exists|z: A| s.contains(z) && f(z) == y || f(x) == y);
        assert(s.map(f).contains(y) <==> exists|z: A| s.contains(z) && f(z) == y);
        assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || f(x) == y);
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
