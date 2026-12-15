use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| s.insert(x).map(f).contains(y) <==>
        s.map(f).insert(f(x)).contains(y)
    by {
        assert forall|a: A| #[trigger] s.insert(x).contains(a) <==>
            s.contains(a) || a == x
        by {
            assert(s.insert(x).contains(a) <==> s.contains(a) || a == x);
        }
        assert(s.insert(x).map(f).contains(y) <==>
            exists|a: A| #[trigger] s.insert(x).contains(a) && f(a) == y)
        by {
            assert(s.insert(x).map(f).contains(y) <==>
                exists|a: A| #[trigger] s.insert(x).contains(a) && f(a) == y);
        }
        assert(s.map(f).insert(f(x)).contains(y) <==>
            exists|a: A| #[trigger] s.contains(a) && f(a) == y || y == f(x))
        by {
            assert(s.map(f).insert(f(x)).contains(y) <==>
                exists|a: A| #[trigger] s.contains(a) && f(a) == y || y == f(x));
        }
        assert(exists|a: A| #[trigger] s.insert(x).contains(a) && f(a) == y <==>
            exists|a: A| #[trigger] s.contains(a) && f(a) == y || y == f(x))
        by {
            assert(exists|a: A| #[trigger] s.insert(x).contains(a) && f(a) == y <==>
                (exists|a: A| #[trigger] s.contains(a) && f(a) == y) || (y == f(x)))
            by {
                assert forall|a: A| #[trigger] s.insert(x).contains(a) && f(a) == y <==>
                    s.contains(a) && f(a) == y || a == x && f(x) == y
                by {
                    assert(s.insert(x).contains(a) && f(a) == y <==>
                        (s.contains(a) && f(a) == y) || (a == x && f(x) == y));
                }
                assert(exists|a: A| #[trigger] s.insert(x).contains(a) && f(a) == y <==>
                    exists|a: A| #[trigger] s.contains(a) && f(a) == y || y == f(x));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!