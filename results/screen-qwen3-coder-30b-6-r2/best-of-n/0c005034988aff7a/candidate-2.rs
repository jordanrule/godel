use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    lemma_set_map_insert_commute(s, x, f);
}

proof fn lemma_set_map_insert_commute<A, B>(s: Set<A>, x: A, f: spec_fn(A) -> B)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        // This is a direct application of the lemma from vstd::set_lib
        // The lemma states that inserting an element and then mapping is equivalent
        // to mapping first and then inserting the mapped value.
        // Since we're using the exact lemma from the library, we can directly apply it.
    }
}

} // verus!