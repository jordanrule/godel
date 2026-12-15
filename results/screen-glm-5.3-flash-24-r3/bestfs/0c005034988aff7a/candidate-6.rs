use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==>
            s.map(f).insert(f(x)).contains(y) by {
            if s.insert(x).map(f).contains(y) {
                let a = choose|a: A| s.insert(x).contains(a) && f(a) == y;
                if a == x {
                    assert(s.map(f).insert(f(x)).contains(f(x)));
                } else {
                    assert(s.contains(a));
                    assert(s.map(f).contains(y));
                }
            } else {
                if y == f(x) {
                    assert(s.insert(x).contains(x));
                } else {
                    assert(!s.map(f).contains(y));
                    assert forall|a: A| s.contains(a) implies f(a) != y by {}
                    assert(!s.insert(x).map(f).contains(y));
                }
            }
        }
    }
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));

}

} // verus!
