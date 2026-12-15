use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        reveal(Set::map);
        reveal(Set::insert);
        let lhs = s.insert(x).map(f);
        let rhs = s.map(f).insert(f(x));
        assert forall|y: B| lhs.contains(y) <==> rhs.contains(y) by {
            assert(lhs.contains(y) <==> exists|x: A| s.insert(x).contains(x) && f(x) == y) by {
                reveal(Set::contains);
            };
            assert(rhs.contains(y) <==> exists|x: A| s.contains(x) && f(x) == y || f(x) == y) by {
                reveal(Set::contains);
                reveal(Set::insert);
            };
            assert(lhs.contains(y) ==> rhs.contains(y)) by {
                if lhs.contains(y) {
                    let z = choose|x: A| s.insert(x).contains(x) && f(x) == y;
                    if s.contains(z) {
                        assert(rhs.contains(y));
                    } else {
                        assert(s.insert(x).contains(z));
                        assert(f(z) == y);
                        assert(f(x) == y);
                        assert(rhs.contains(y));
                    }
                }
            };
            assert(rhs.contains(y) ==> lhs.contains(y)) by {
                if rhs.contains(y) {
                    if s.contains(x) && f(x) == y {
                        assert(lhs.contains(y));
                    } else {
                        let z = choose|x: A| s.contains(x) && f(x) == y;
                        assert(lhs.contains(y));
                    }
                }
            };
        }
    }
}

} // verus!