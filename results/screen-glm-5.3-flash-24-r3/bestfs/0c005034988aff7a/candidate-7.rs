use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert forall|b: B| s.insert(x).map(f).contains(b) implies s.map(f).insert(f(x)).contains(b) by {
        let a = choose|a: A| s.insert(x).contains(a) && f(a) == b;
        assert(f(a) == b);
        if a == x {
            assert(s.map(f).insert(f(x)).contains(f(x)));
        } else {
            assert(s.contains(a));
            assert(s.map(f).contains(b));
        }
    }
    assert(s.insert(x).map(f).subset_of(s.map(f).insert(f(x))));

    assert forall|b: B| s.map(f).insert(f(x)).contains(b) implies s.insert(x).map(f).contains(b) by {
        if b == f(x) {
            assert(s.insert(x).map(f).contains(f(x)));
        } else {
            let a = choose|a: A| s.contains(a) && f(a) == b;
            assert(s.insert(x).contains(a));
            assert(s.insert(x).map(f).contains(b));
        }
    }
    assert(s.map(f).insert(f(x)).subset_of(s.insert(x).map(f)));

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));

}

} // verus!
