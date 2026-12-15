use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
            reveal(Set::map);
        }
        assert(s.map(f).insert(f(x)).contains(y) <==> (y == f(x) || exists|z: A| z in s && f(z) == y)) by {
            reveal(Set::insert);
        }
        if s.insert(x).map(f).contains(y) {
            assert(exists|z: A| z in s.insert(x) && f(z) == y);
            match choose|z: A| z in s.insert(x) && f(z) == y {
                z => {
                    if z == x {
                        assert(f(x) == y);
                        assert(s.map(f).insert(f(x)).contains(y));
                    } else {
                        assert(z in s);
                        assert(exists|z2: A| z2 in s && f(z2) == y);
                        assert(s.map(f).insert(f(x)).contains(y));
                    }
                }
            }
        } else {
            assert(!exists|z: A| z in s.insert(x) && f(z) == y);
            assert(!exists|z: A| z in s && f(z) == y || y == f(x));
            assert(s.map(f).insert(f(x)).contains(y) == false);
        }
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        assert(s.map(f).insert(f(x)).contains(y) <==> (y == f(x) || exists|z: A| z in s && f(z) == y)) by {
            reveal(Set::insert);
        }
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
            reveal(Set::map);
        }

        if s.map(f).insert(f(x)).contains(y) {
            if y == f(x) {
                assert(exists|z: A| z in s.insert(x) && f(z) == y);
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(exists|z: A| z in s && f(z) == y);
                assert(exists|z: A| z in s.insert(x) && f(z) == y);
                assert(s.insert(x).map(f).contains(y));
            }
        } else {
            assert(!exists|z: A| z in s.insert(x) && f(z) == y);
            assert(!exists|z: A| z in s && f(z) == y && y != f(x));
            assert(s.insert(x).map(f).contains(y) == false);
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
