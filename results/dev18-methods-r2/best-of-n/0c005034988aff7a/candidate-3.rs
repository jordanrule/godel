use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        if s.insert(x).map(f).contains(y) {
            reveal(Set::map);
            let witness = choose|z: A| s.insert(x).contains(z) && f(z) == y;
            if s.contains(witness) {
                assert(s.map(f).contains(f(witness)));
                assert(s.map(f).insert(f(x)).contains(f(witness)));
            } else {
                assert(witness == x);
                assert(s.map(f).insert(f(x)).contains(f(x)));
            }
        }
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        if s.map(f).insert(f(x)).contains(y) {
            if s.map(f).contains(y) {
                reveal(Set::map);
                let witness = choose|z: A| s.contains(z) && f(z) == y;
                assert(s.insert(x).contains(witness));
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(y == f(x));
                assert(s.insert(x).contains(x));
                assert(s.insert(x).map(f).contains(f(x)));
            }
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!