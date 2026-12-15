use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
            reveal(Set::map);
            assert forall|z: A| #[trigger] s.insert(x).contains(z) <==> (z in s || z == x) by {
                assert(s.insert(x).contains(z) <==> (z in s || z == x));
            }
        }
        assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || f(x) == y) by {
            reveal(Set::insert);
        }

        if s.insert(x).map(f).contains(y) {
            assert(exists|z: A| z in s.insert(x) && f(z) == y);
            if x in s.insert(x) {
                assert(x in s || x == x);
                if x == x {
                    assert(f(x) == y);
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            } else {
                assert(z in s);
                assert(f(z) == y);
                assert(s.map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            }
        } else {
            assert(!exists|z: A| z in s.insert(x) && f(z) == y);
            assert(!exists|z: A| z in s && f(z) == y || f(x) == y);
            if f(x) == y {
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(!f(x) == y);
                assert(forall|z: A| z in s ==> f(z) != y);
                assert(s.map(f).contains(y) == false);
                assert(s.map(f).insert(f(x)).contains(y) == false);
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!