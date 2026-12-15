use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| y ∈ s.insert(x) ==> f(y) ∈ s.map(f).insert(f(x))) by {
        assert(forall|y: A| y ∈ s ==> f(y) ∈ s.map(f)) by {
            reveal(Set::map);
        }
        assert(forall|y: A| y ∈ s.insert(x) && !(y ∈ s) ==> f(y) == f(x) && f(x) ∈ s.map(f).insert(f(x))) by {
            reveal(Set::map);
        }
    }

    assert(forall|z: B| z ∈ s.map(f).insert(f(x)) ==> z ∈ s.insert(x).map(f)) by {
        assert(forall|z: B| z ∈ s.map(f) ==> z ∈ s.insert(x).map(f)) by {
            reveal(Set::map);
        }
        assert(forall|z: B| z == f(x) && f(x) ∈ s.map(f).insert(f(x)) ==> z ∈ s.insert(x).map(f)) by {
            reveal(Set::map);
        }
    }

    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
