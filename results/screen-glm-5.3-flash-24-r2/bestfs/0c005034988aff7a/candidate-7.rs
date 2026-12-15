use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).contains(x));
    assert(s.map(f).contains(f(x)));
    assert forall|b: B| s.insert(x).map(f).contains(b) <==> s.map(f).insert(f(x)).contains(b) by {
        if b === f(x) {
            assert(s.insert(x).map(f).contains(b));
            assert(s.map(f).insert(f(x)).contains(b));
        } else {
            if s.insert(x).map(f).contains(b) {
                let a = choose|a: A| s.insert(x).contains(a) && f(a) === b;
                assert(a !== x) by {
                    if a === x {
                        assert(f(a) === f(x));
                        assert(b === f(x));
                    }
                }
                assert(s.contains(a));
                assert(s.map(f).contains(b));
                assert(s.map(f).insert(f(x)).contains(b));
            }
            if s.map(f).insert(f(x)).contains(b) {
                if s.map(f).contains(b) {
                    let a = choose|a: A| s.contains(a) && f(a) === b;
                    assert(s.insert(x).contains(a));
                    assert(s.insert(x).map(f).contains(b));
                } else {
                    assert(b === f(x));
                }
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

} // verus!
