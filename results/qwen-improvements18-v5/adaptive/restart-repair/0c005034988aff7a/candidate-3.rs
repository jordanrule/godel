use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert forall|a: A| #[trigger] s.insert(x).map(f).contains(f(a)) <==> s.map(f).insert(f(x)).contains(f(a)) by {
            reveal(Set::map);
            assert(s.insert(x).map(f).contains(f(a)) <==> s.map(f).insert(f(x)).contains(f(a)));
        }
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
