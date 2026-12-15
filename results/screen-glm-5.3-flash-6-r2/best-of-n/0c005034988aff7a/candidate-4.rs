use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if y == f(x) {
            assert(s.insert(x).contains(x));
            assert(s.insert(x).map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            if s.insert(x).map(f).contains(y) {
                let a = choose|a: A| #[trigger] f(a) == y && s.insert(x).map(f).contains(y);
                assert(s.insert(x).contains(a));
                assert(s.contains(a) || a == x);
                if a == x {
                    assert(f(x) == y);
                    assert(false);
                }
                assert(s.contains(a));
                assert(s.map(f).contains(y));
            }
            if s.map(f).insert(f(x)).contains(y) {
                if s.map(f).contains(y) {
                    let a = choose|a: A| #[trigger] f(a) == y && s.map(f).contains(y);
                    assert(s.contains(a));
                    assert(s.insert(x).contains(a));
                    assert(s.insert(x).map(f).contains(y));
                } else {
                    assert(f(x) == y);
                    assert(false);
                }
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));

}

} // verus!
