use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            if s.insert(x).map(f).contains(y) {
                let w = choose|a: A| s.insert(x).contains(a) && f(a) == y;
                if a == x {
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    assert(s.contains(a));
                    assert(s.map(f).contains(f(a)));
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            } else {
                if s.map(f).insert(f(x)).contains(y) {
                    if y == f(x) {
                        assert(s.insert(x).contains(x));
                        assert(f(x) == y);
                        assert(s.insert(x).map(f).contains(y));
                    } else {
                        assert(s.map(f).contains(y));
                        let w = choose|a: A| s.contains(a) && f(a) == y;
                        assert(a != x) by {
                            if a == x {
                                assert(f(x) == y);
                            }
                        }
                        assert(s.insert(x).contains(a));
                        assert(s.insert(x).map(f).contains(y));
                    }
                }
            }
        }
    }
}

} // verus!
