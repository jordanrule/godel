use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        reveal(Set::filter_map);
        assert forall|y: A| #[trigger] s.insert(x).filter_map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert(s.insert(x).filter_map(f).contains(y) <==> (s.insert(x).contains(y) && f(y) == y)) by {
                reveal(Set::filter_map);
            };
            assert(s.map(f).insert(f(x)).contains(y) <==> (s.contains(y) && f(y) == y || y == x && f(x) == y)) by {
                reveal(Set::filter_map);
            };
        }
    }
}

} // verus!
