use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        if s.insert(x).map(f).contains(y) {
            let witness = choose|z: A| s.insert(x).contains(z) && f(z) == y;
            assert(s.insert(x).contains(witness));
            assert(s.contains(witness) || witness == x);
            if witness == x {
                assert(s.map(f).contains(f(x)));
                assert(s.map(f).insert(f(x)).contains(f(x)));
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(s.contains(witness));
                assert(s.map(f).contains(f(witness)));
                assert(s.map(f).insert(f(x)).contains(f(witness)));
                assert(s.map(f).insert(f(x)).contains(y));
            }
        }
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        if s.map(f).insert(f(x)).contains(y) {
            assert(s.map(f).contains(y) || y == f(x));
            if y == f(x) {
                assert(s.insert(x).contains(x));
                assert(s.insert(x).map(f).contains(f(x)));
            } else {
                let witness = choose|z: A| s.contains(z) && f(z) == y;
                assert(s.contains(witness));
                assert(s.insert(x).contains(witness));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!