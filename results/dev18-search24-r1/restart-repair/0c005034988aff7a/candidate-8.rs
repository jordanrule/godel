use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
                reveal(Set::map);
            };
            assert(s.map(f).insert(f(x)).contains(y) <==> exists|z: A| z in s && f(z) == y || f(x) == y) by {
                reveal(Set::map);
            };
            if y in s.insert(x).map(f) {
                let z = choose|z: A| z in s.insert(x) && f(z) == y;
                if z == x {
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    assert(s.insert(x).contains(z));
                    assert(s.map(f).contains(y));
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            } else {
                assert(!exists|z: A| z in s.insert(x) && f(z) == y);
                assert(!exists|z: A| z in s && f(z) == y || f(x) == y);
                assert(!s.map(f).insert(f(x)).contains(y));
            }
        }
    }
}

} // verus!
