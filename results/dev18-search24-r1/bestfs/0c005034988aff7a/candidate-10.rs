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
        assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
                reveal(Set::map);
                reveal(Set::insert);
            }
            assert(s.map(f).insert(f(x)).contains(y) <==> exists|z: A| z in s && f(z) == y || (z == x && f(x) == y)) by {
                reveal(Set::map);
                reveal(Set::insert);
            }
            if y == f(x) {
                assert(exists|z: A| z in s.insert(x) && f(z) == y <==> exists|z: A| z in s && f(z) == y || (z == x && f(x) == y));
            } else {
                assert(exists|z: A| z in s.insert(x) && f(z) == y <==> exists|z: A| z in s && f(z) == y);
            }
        }
    }
}

} // verus!
