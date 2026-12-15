use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.map(f).insert(f(x)).contains(f(y))
        by {
            if s.insert(x).contains(y) {
                if y == x {
                    assert(f(y) == f(x));
                    assert(s.map(f).insert(f(x)).contains(f(x)));
                } else {
                    assert(s.contains(y));
                    assert(s.map(f).contains(f(y)));
                    assert(s.map(f).insert(f(x)).contains(f(y)));
                }
            }
        }
    assert forall|z: B| #[trigger] s.map(f).insert(f(x)).contains(z) ==> s.insert(x).map(f).contains(z)
        by {
            if s.map(f).insert(f(x)).contains(z) {
                if z == f(x) {
                    assert(s.insert(x).contains(x));
                    assert(s.insert(x).map(f).contains(f(x)));
                } else {
                    assert(s.map(f).contains(z));
                    let y = choose|y: A| s.contains(y) && f(y) == z;
                    assert(s.insert(x).contains(y));
                    assert(s.insert(x).map(f).contains(z));
                }
            }
        }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
