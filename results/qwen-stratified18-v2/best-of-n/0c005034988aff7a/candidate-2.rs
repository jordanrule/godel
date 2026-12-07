use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    reveal(Set::insert);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert forall|elt: A| #[trigger] s.insert(x).contains(elt) <==> s.contains(elt) || elt == x by {
                // Case analysis on whether elt is x or not
                if elt == x {
                    assert(s.insert(x).contains(elt));
                    assert(!s.contains(elt));
                } else {
                    assert(s.insert(x).contains(elt) <==> s.contains(elt));
                }
            }
            // Use the definition of map to show element containment equivalence
            assert(s.insert(x).map(f).contains(y) <==> exists|elt: A| s.insert(x).contains(elt) && f(elt) == y);
            assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y) || y == f(x));
            assert(s.map(f).contains(y) <==> exists|elt: A| s.contains(elt) && f(elt) == y);
            // The two conditions are equivalent by the above logic
            if exists|elt: A| s.insert(x).contains(elt) && f(elt) == y {
                let elt witness = choose|elt: A| s.insert(x).contains(elt) && f(elt) == y;
                if elt == x {
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    assert(s.map(f).contains(y));
                    assert(s.map(f).insert(f(x)).contains(y));
                }
            } else {
                // If not in the map of s, it must be that y == f(x) for the insert to hold
                if y == f(x) {
                    assert(s.map(f).insert(f(x)).contains(y));
                } else {
                    assert(!s.map(f).insert(f(x)).contains(y));
                }
            }
        }
    }
}

} // verus!