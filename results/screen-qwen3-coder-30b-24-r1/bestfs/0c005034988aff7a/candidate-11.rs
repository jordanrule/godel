use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_insert_map_helper<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    lemma_set_map_insert(s, f, x);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    lemma_set_insert_map_helper(s, f, x);
}

} // verus!