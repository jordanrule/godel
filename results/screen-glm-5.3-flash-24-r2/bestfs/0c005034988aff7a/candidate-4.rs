use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        if s.contains(x) {
            assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
                assert(s.insert(x) =~= s);
            }
        } else {
            assert(!s.insert(x).contains(x));
            assert(!s.map(f).contains(f(x)));
            assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
                if y == f(x) {
                    assert(s.insert(x).map(f).contains(y));
                } else {
                    assert(s.insert(x).map(f).contains(y) ==> s.contains(x));
                }
            }
        }
    }
}

} // verus!
