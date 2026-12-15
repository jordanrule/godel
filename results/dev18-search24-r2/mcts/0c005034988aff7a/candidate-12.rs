use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert_commute<A, B>(self_: Set<A>, elt: A, f: spec_fn(A) -> B)
    ensures
        self_.insert(elt).map(f) =~= self_.map(f).insert(f(elt)),
{
    reveal(Set::map);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    lemma_set_map_insert_commute(s, x, f);
}

} // verus!