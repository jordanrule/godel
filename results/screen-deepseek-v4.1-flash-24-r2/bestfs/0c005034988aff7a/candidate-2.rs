use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B|
            s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y)
        by {
            reveal(Set::map);
        };
    };
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));

}

} // verus!
