use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert forall|y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if y == f(x) {
            assert(s.insert(x).map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            if s.insert(x).map(f).contains(y) {
                let z = choose|z: A| s.insert(x).contains(z) && f(z) == y;
                assert(z != x && s.contains(z));
                assert(s.map(f).contains(y));
            }
            if s.map(f).insert(f(x)).contains(y) {
                assert(s.map(f).contains(y));
                let z = choose|z: A| s.contains(z) && f(z) == y;
                assert(s.insert(x).contains(z));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));

}

} // verus!
