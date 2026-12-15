use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    if s.contains(x) {
        assert(s.insert(x) =~= s);
        assert(s.insert(x).map(f) =~= s.map(f));
        assert(s.map(f).contains(f(x))) by {
            let a = choose|a: A| s.contains(a) &&& f(a) === f(x);
            assert(s.contains(a) &&& f(a) === f(x));
        }
    } else {
        assert(!s.map(f).contains(f(x))) by {
            assert forall|y: B| s.map(f).contains(y) implies y !== f(x) by {
                let a = choose|a: A| s.contains(a) &&& f(a) === y;
                assert(s.contains(a) &&& f(a) === y);
                assert(a !== x);
            }
        }
    }
    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if s.insert(x).map(f).contains(y) {
            if x === y {
            } else {
                let a = choose|a: A| s.insert(x).contains(a) &&& f(a) === y;
                assert(s.contains(a) &&& f(a) === y);
            }
        }
        if s.map(f).insert(f(x)).contains(y) {
            if y === f(x) {
                assert(s.insert(x).contains(x) &&& f(x) === y);
            } else {
                let a = choose|a: A| s.contains(a) &&& f(a) === y;
                assert(s.insert(x).contains(a) &&& f(a) === y);
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));

}

} // verus!
