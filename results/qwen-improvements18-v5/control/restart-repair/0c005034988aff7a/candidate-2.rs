use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert forall|z: A| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) && z == x || s.contains(z) && f(z) == y by {
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) && x == x || s.contains(x) && f(x) == y);
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || s.contains(x) && f(x) == y);
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || s.contains(x) && f(x) == y);
        }
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y) || s.contains(x) && f(x) == y);
        assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
