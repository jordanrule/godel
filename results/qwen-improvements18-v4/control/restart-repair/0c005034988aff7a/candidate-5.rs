use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| s.insert(x).contains(z) && f(z) == y);
        assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || s.contains(x) && f(x) == y);
        assert forall|z: A| s.insert(x).contains(z) && f(z) == y implies s.contains(z) && f(z) == y by {
            if s.contains(z) {
                // z is in s, so the implication holds
            } else {
                // z must be x, since s.insert(x) contains z but s does not
                assert(z == x) by {
                    reveal(Set::insert);
                    assert(s.insert(x).contains(z) ==> s.contains(z) || z == x);
                    assert(s.insert(x).contains(z));
                    assert(s.contains(z) == false);
                    assert(z == x);
                }
                assert(f(x) == y);
            }
        }
        assert forall|z: A| s.contains(z) && f(z) == y implies s.insert(x).contains(z) && f(z) == y by {
            if s.contains(z) {
                // z is in s, so it's also in s.insert(x)
            } else {
                // z must be x, but s does not contain x, so this case is impossible
                assert(z == x) by {
                    reveal(Set::insert);
                    assert(s.contains(z) ==> s.insert(x).contains(z));
                    assert(s.contains(z) == false);
                    assert(false);
                }
            }
        }
        if s.contains(x) {
            // If x is already in s, then x is not added by insert
            assert(s.insert(x) == s);
            assert(s.map(f) == s.map(f));
            assert(s.map(f).insert(f(x)) == s.map(f).insert(f(x)));
        } else {
            // If x is not in s, then s.insert(x) adds x
            assert(s.insert(x).contains(x));
            assert(s.contains(x) == false);
            assert(s.map(f).insert(f(x)).contains(f(x)));
            assert(s.map(f).contains(f(x)) == false);
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
