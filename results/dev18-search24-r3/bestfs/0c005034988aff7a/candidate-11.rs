use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    // The lemma we need is actually named differently in vstd.
    // Looking at the available lemmas, we should use:
    // lemma_set_map_insert_commute
    reveal(vstd::set_lib::lemma_set_map_insert_commute);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        vstd::set_lib::lemma_set_map_insert_commute(s, x, f);
    }
}

} // verus!
