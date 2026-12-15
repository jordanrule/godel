use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: A| #[trigger] s.insert(x).map(f)[y] == s.map(f).insert(f(x))[y] by {
        if s.insert(x).contains(y) {
            if y == x {
                assert(s.insert(x).map(f)[y] == f(x));
                assert(s.map(f).insert(f(x)).contains(f(x)));
                assert(s.map(f).insert(f(x))[y] == f(x));
            } else {
                assert(s.insert(x).contains(y));
                assert(s.contains(y));
                assert(s.map(f)[y] == f(y));
                assert(s.map(f).insert(f(x)).contains(f(y)));
                assert(s.map(f).insert(f(x))[y] == f(y));
            }
        } else {
            assert(!s.insert(x).contains(y));
            assert(!s.contains(y) || y == x);
            if y == x {
                assert(false);
            } else {
                assert(!s.contains(y));
                assert(!s.map(f).contains(f(y)));
                assert(!s.map(f).insert(f(x)).contains(f(y)));
            }
        }
    }
}

} // verus!
