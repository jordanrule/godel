use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) ==> exists|z: A| z in s.insert(x) && f(z) == y);
        if s.insert(x).map(f).contains(y) {
            let z = choose|z: A| z in s.insert(x) && f(z) == y;
            if z == x {
                assert(s.map(f).contains(f(x)));
                assert(s.map(f).insert(f(x)).contains(f(x)));
            } else {
                assert(s.contains(z));
                assert(s.map(f).contains(f(z)));
                assert(s.map(f).insert(f(x)).contains(f(z)));
            }
        }
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        assert(s.map(f).insert(f(x)).contains(y) ==> exists|z: A| z in s || z == x && f(z) == y);
        if s.map(f).insert(f(x)).contains(y) {
            let z = choose|z: A| z in s || z == x && f(z) == y;
            if z == x {
                assert(s.insert(x).contains(x));
                assert(f(x) == y);
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.contains(z));
                assert(f(z) == y);
                assert(s.insert(x).contains(z));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
