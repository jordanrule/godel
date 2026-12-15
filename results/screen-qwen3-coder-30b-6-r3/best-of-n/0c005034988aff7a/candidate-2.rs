use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert(s.insert(x).map(f).contains(y) <==> exists|z: A| z in s.insert(x) && f(z) == y) by {
                reveal(Set::map);
            }
            assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || y == f(x)) by {
                reveal(Set::insert);
            }
            if s.insert(x).map(f).contains(y) {
                if x in s.insert(x) && f(x) == y {
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    let z = choose|z: A| z in s && f(z) == y;
                    assert(s.map(f).contains(y));
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            } else {
                if y == f(x) {
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    assert(!s.map(f).contains(y));
                    assert(!s.map(f).insert(f(x)).contains(y));
                }
            }
        }
    }
}

} // verus!