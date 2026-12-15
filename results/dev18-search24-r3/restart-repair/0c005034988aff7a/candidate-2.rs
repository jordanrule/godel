use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| #[trigger] s.insert(x).contains(z) && f(z) == y) by {
            reveal(Set::map);
        }
        assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || f(x) == y) by {
            reveal(Set::insert);
        }
        if s.insert(x).map(f).contains(y) {
            if s.contains(x) && f(x) == y {
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(exists|z: A| s.contains(z) && f(z) == y);
                assert(s.map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            }
        } else {
            assert(!s.map(f).contains(y) || f(x) != y);
            if f(x) == y {
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(!s.map(f).contains(y));
                assert(!exists|z: A| s.contains(z) && f(z) == y);
                assert(!s.insert(x).contains(x) || !exists|z: A| s.insert(x).contains(z) && f(z) == y);
                assert(!s.insert(x).contains(x) || !s.insert(x).map(f).contains(y));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!