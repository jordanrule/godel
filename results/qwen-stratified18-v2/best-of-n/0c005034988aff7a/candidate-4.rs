use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: A| #[trigger] s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        reveal(Set::insert);
        assert(s.insert(x).map(f).contains(f(y)) <==> s.map(f).contains(f(y)) && s.contains(x) ==> f(y) == f(x)) by {
            // The left side of the equivalence is true iff y is in s or y equals x
            // The right side is true iff y is in s or y equals x (since f(x) is inserted)
            // So both sides are equivalent.
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!