use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) implies s.map(f).insert(f(x)).contains(y) by {
        if s.insert(x).map(f).contains(y) {
            let w = choose|w: A| s.insert(x).contains(w) && f(w) == y;
            assert(s.contains(w) || w == x);
            if s.contains(w) {
                assert(s.map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(f(x) == y);
                assert(s.map(f).insert(f(x)).contains(y));
            }
        }
    }

    assert forall|y: B| #[trigger] s.map(f).insert(f(x)).contains(y) implies s.insert(x).map(f).contains(y) by {
        if s.map(f).insert(f(x)).contains(y) {
            if s.map(f).contains(y) {
                let w = choose|w: A| s.contains(w) && f(w) == y;
                assert(s.insert(x).contains(w));
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(y == f(x));
                assert(s.insert(x).contains(x));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!