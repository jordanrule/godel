use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert_pointwise<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.insert(x).map(f).contains(f(y)),
        forall|y: A| #[trigger] s.map(f).contains(y) ==> s.insert(x).map(f).contains(y),
{
    reveal(Set::map);
    assert(forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.insert(x).map(f).contains(f(y)));
    assert(forall|y: A| #[trigger] s.map(f).contains(y) ==> s.insert(x).map(f).contains(y));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    lemma_set_map_insert_pointwise(s, f, x);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!