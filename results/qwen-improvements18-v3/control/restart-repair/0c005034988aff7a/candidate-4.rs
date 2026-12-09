use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y| #[trigger] s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        assert(s.insert(x).map(f).contains(f(y)) <== s.map(f).contains(f(y)) && s.contains(x) ==> f(y) == f(x));
        assert(s.insert(x).map(f).contains(f(y)) ==> s.map(f).contains(f(y)) || s.contains(x) && f(y) == f(x));
        assert(s.insert(x).map(f).contains(f(y)) <== s.map(f).insert(f(x)).contains(f(y)));
        assert(s.insert(x).map(f).contains(f(y)) ==> s.map(f).insert(f(x)).contains(f(y)));
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!