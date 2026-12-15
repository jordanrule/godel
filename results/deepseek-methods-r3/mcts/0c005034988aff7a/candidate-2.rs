use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if y == f(x) {
            assert(s.insert(x).contains(x));
        } else {
            assert(s.insert(x).contains(x) ==> f(x) == y);
        }
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
