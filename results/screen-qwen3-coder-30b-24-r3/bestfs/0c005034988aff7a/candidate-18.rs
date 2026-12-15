use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    reveal(Set::insert);
    lemma_filter_map_insert(s, f, x);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
