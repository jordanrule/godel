use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            if y == f(x) {
                assert(s.insert(x).map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(s.insert(x).map(f).contains(y) <==> s.contains(x) && x == x || s.contains(x) && f(x) == y) by {
                    assert(s.insert(x).contains(x));
                }
                assert(s.insert(x).map(f).contains(y) <==> exists|z: A| s.insert(x).contains(z) && f(z) == y);
                assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || y == f(x));
                assert(s.map(f).contains(y) <==> exists|z: A| s.contains(z) && f(z) == y);
                if s.insert(x).map(f).contains(y) {
                    let w = choose|z: A| s.insert(x).contains(z) && f(z) == y;
                    if s.contains(w) {
                        assert(s.map(f).contains(y));
                    } else {
                        assert(w == x);
                        assert(y == f(x));
                        assert(s.map(f).insert(f(x)).contains(y));
                    }
                }
                if s.map(f).insert(f(x)).contains(y) {
                    if s.map(f).contains(y) {
                        let w = choose|z: A| s.contains(z) && f(z) == y;
                        assert(s.insert(x).contains(w));
                        assert(s.insert(x).map(f).contains(y));
                    } else {
                        assert(y == f(x));
                        assert(s.insert(x).contains(x));
                        assert(s.insert(x).map(f).contains(y));
                    }
                }
            }
        }
    }
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));

}

} // verus!
