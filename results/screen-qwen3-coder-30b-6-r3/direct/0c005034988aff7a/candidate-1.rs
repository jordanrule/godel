use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y| #[trigger] s.insert(x).contains(y) ==> s.map(f).insert(f(x)).contains(f(y)) by {
            if s.insert(x).contains(y) {
                if y == x {
                    assert(s.insert(x).contains(y));
                    assert(s.map(f).insert(f(x)).contains(f(x)));
                } else {
                    assert(s.contains(y));
                    assert(s.map(f).contains(f(y)));
                    assert(s.map(f).insert(f(x)).contains(f(y)));
                }
            }
        }
        assert forall|y| #[trigger] s.map(f).insert(f(x)).contains(y) ==> s.insert(x).contains(y) by {
            if s.map(f).insert(f(x)).contains(y) {
                if y == f(x) {
                    assert(s.insert(x).contains(x));
                } else {
                    assert(s.map(f).contains(y));
                    assert_exists|z| s.contains(z) && f(z) == y;
                    let z = choose|z| s.contains(z) && f(z) == y;
                    assert(s.insert(x).contains(z));
                }
            }
        }
    }
}

} // verus!