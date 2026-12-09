use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert forall|z: A| #[trigger] s.insert(x).map(f).contains(f(z)) <==> s.map(f).insert(f(x)).contains(f(z)) by {
            assert(s.insert(x).map(f).contains(f(z)) <==> s.map(f).contains(f(z)) && s.insert(x).map(f).contains(f(x)) <==> s.map(f).contains(f(x)) || s.insert(x).map(f).contains(f(z)) <==> s.map(f).contains(f(z)) && s.insert(x).map(f).contains(f(x)) <==> s.map(f).contains(f(x)));
        }
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) && s.insert(x).map(f).contains(f(x)) <==> s.map(f).contains(f(x)) || s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) && s.insert(x).map(f).contains(f(x)) <==> s.map(f).contains(f(x)));
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
