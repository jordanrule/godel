use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(forall|y: A| #[trigger] y ∈ s.insert(x) ==> #[trigger] f(y) ∈ s.insert(x).map(f));
    assert(forall|y: A| #[trigger] y ∈ s.insert(x) ==> #[trigger] f(y) ∈ s.map(f).insert(f(x)));
    assert(forall|y: B| #[trigger] y ∈ s.insert(x).map(f) ==> #[trigger] y ∈ s.map(f).insert(f(x)));
    assert(forall|y: B| #[trigger] y ∈ s.map(f).insert(f(x)) ==> #[trigger] y ∈ s.insert(x).map(f));
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
