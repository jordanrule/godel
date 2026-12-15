use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: A| #[trigger] s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        assert(s.insert(x).map(f).contains(f(y)) <==> exists|z: A| s.insert(x).contains(z) && f(z) == f(y)) by {
            reveal(Set::map);
        }
        assert(s.map(f).contains(f(y)) <==> exists|z: A| s.contains(z) && f(z) == f(y)) by {
            reveal(Set::map);
        }
        assert(s.insert(x).contains(y) <==> s.contains(y) || y == x) by {
            // Directly true by definition of insert
        }
        assert(s.contains(x) && y == x ==> s.contains(y) || s.contains(x) && y == x) by {
            // Trivial implication
        }
        assert(s.contains(y) || s.contains(x) && y == x ==> s.contains(y) || s.contains(x) && y == x) by {
            // Trivial implication
        }
        assert(s.insert(x).map(f).contains(f(y)) <==> s.map(f).contains(f(y)) && s.contains(y) || s.contains(x) && y == x) by {
            // Combine the above assertions to show the equivalence
            assert(s.insert(x).map(f).contains(f(y)) <==> exists|z: A| s.insert(x).contains(z) && f(z) == f(y));
            assert(exists|z: A| s.insert(x).contains(z) && f(z) == f(y) <==> s.map(f).contains(f(y)) && s.contains(y) || s.contains(x) && y == x);
        }
        assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)) || f(y) == f(x)) by {
            // Directly from definition of insert on sets
        }
        if s.contains(y) {
            assert(s.map(f).contains(f(y)) <==> s.map(f).contains(f(y)) && s.contains(y));
            assert(s.insert(x).map(f).contains(f(y)) <==> s.map(f).contains(f(y)) && s.contains(y));
            assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)) || f(y) == f(x));
        } else if y == x {
            assert(s.insert(x).map(f).contains(f(y)) <==> s.contains(x) && f(x) == f(y));
            assert(s.contains(x) && f(x) == f(y) <==> f(y) == f(x));
            assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)) || f(y) == f(x));
        } else {
            assert(!s.contains(y));
            assert(s.insert(x).map(f).contains(f(y)) <==> false);
            assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)) || f(y) == f(x));
            assert(s.map(f).contains(f(y)) <==> false);
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
