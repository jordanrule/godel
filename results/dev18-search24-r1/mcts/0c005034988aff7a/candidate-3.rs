use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        reveal(Set::map);
        assert(s.insert(x).map(f).contains(y) == exists|z: A| z in s.insert(x) && f(z) == y);
        assert(s.map(f).insert(f(x)).contains(y) == (exists|z: A| z in s && f(z) == y) || (f(x) == y));
        if s.insert(x).map(f).contains(y) {
            let z = choose|z: A| z in s.insert(x) && f(z) == y;
            if z == x {
                assert(f(x) == y);
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(z in s);
                assert(exists|z: A| z in s && f(z) == y);
                assert(s.map(f).insert(f(x)).contains(y));
            }
        }
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        reveal(Set::map);
        assert(s.map(f).insert(f(x)).contains(y) == (exists|z: A| z in s && f(z) == y) || (f(x) == y));
        assert(s.insert(x).map(f).contains(y) == exists|z: A| z in s.insert(x) && f(z) == y);
        if s.map(f).insert(f(x)).contains(y) {
            if f(x) == y {
                assert(s.insert(x).contains(x));
                assert(exists|z: A| z in s.insert(x) && f(z) == y);
                assert(s.insert(x).map(f).contains(y));
            } else {
                let z = choose|z: A| z in s && f(z) == y;
                assert(z in s.insert(x));
                assert(exists|z: A| z in s.insert(x) && f(z) == y);
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
