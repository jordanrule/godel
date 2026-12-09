use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: A| #[trigger] s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        if s.insert(x).map(f).contains(f(y)) {
            if s.contains(y) {
                assert(s.insert(x).map(f).contains(f(y)) <==> s.map(f).contains(f(y)));
                assert(s.map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)));
            } else {
                assert(s.insert(x).map(f).contains(f(y)) <==> s.contains(x) && f(y) == f(x));
                assert(s.contains(x) && f(y) == f(x) ==> s.map(f).insert(f(x)).contains(f(y)));
            }
        } else {
            assert(!s.insert(x).map(f).contains(f(y)));
            assert(!s.map(f).insert(f(x)).contains(f(y)));
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
