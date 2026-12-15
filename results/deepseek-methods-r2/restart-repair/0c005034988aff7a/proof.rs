use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
assert forall|y: B|
    #[trigger] s.insert(x).map(f).contains(y)
        <==> s.map(f).insert(f(x)).contains(y)
by {
    if s.insert(x).map(f).contains(y) {
        assert(exists|z: A| s.insert(x).contains(z) && f(z) == y);
        let z = choose|z: A| s.insert(x).contains(z) && f(z) == y;
        if z == x {
            assert(y == f(x));
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            assert(s.contains(z));
            assert(s.map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        }
    }
    if s.map(f).insert(f(x)).contains(y) {
        if y == f(x) {
            assert(s.insert(x).contains(x));
            assert(s.insert(x).map(f).contains(y));
        } else {
            assert(s.map(f).contains(y));
            assert(exists|z: A| s.contains(z) && f(z) == y);
            let z = choose|z: A| s.contains(z) && f(z) == y;
            assert(s.insert(x).contains(z));
            assert(s.insert(x).map(f).contains(y));
        }
    }
};
assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

} // verus!
