use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if y == f(x) {
            assert(s.insert(x).contains(x));
            assert(s.insert(x).map(f).contains(y)) by {
                assert(f(x) == y);
            }
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y)) by {
                assert forall|a: A|
                    s.insert(x).contains(a) && f(a) == y <==> s.contains(a) && f(a) == y by {
                    if s.insert(x).contains(a) && f(a) == y {
                        if a == x {
                            assert(f(a) == y);
                            assert(f(x) == y);
                            assert(false);
                        } else {
                            assert(s.contains(a));
                        }
                    }
                }
                assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y));
            }
            assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y)) by {
                if s.map(f).insert(f(x)).contains(y) {
                    if !s.map(f).contains(y) {
                        assert(y == f(x));
                        assert(false);
                    }
                }
            }
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y));
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
