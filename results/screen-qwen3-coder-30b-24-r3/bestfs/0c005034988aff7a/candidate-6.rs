use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert forall|z: A| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || (s.insert(x).contains(z) && z == x && f(z) == y) by {
            // Case analysis on whether y is in the image of s.map(f) or comes from x
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| s.insert(x).contains(z) && f(z) == y);
            assert(s.map(f).contains(y) <==> exists|z: A| s.contains(z) && f(z) == y);
            assert(s.insert(x).contains(z) <==> s.contains(z) || z == x);
            if s.insert(x).map(f).contains(y) {
                let z = choose|z: A| s.insert(x).contains(z) && f(z) == y;
                if z == x {
                    assert(s.map(f).contains(y) || f(x) == y);
                } else {
                    assert(s.contains(z) && f(z) == y);
                    assert(s.map(f).contains(y));
                }
            } else {
                assert(!exists|z: A| s.insert(x).contains(z) && f(z) == y);
                assert(!exists|z: A| s.contains(z) && f(z) == y || (s.insert(x).contains(z) && z == x && f(z) == y));
            }
        }
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || (s.insert(x).contains(x) && f(x) == y));
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || f(x) == y);
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
