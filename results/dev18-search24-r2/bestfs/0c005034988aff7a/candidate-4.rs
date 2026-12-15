use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    let dummy = |a: A| -> Option<B> {
        if a == x {
            Some(f(a))
        } else {
            None
        }
    };
    lemma_filter_map_insert(s, dummy, x);
    assert(s.insert(x).map(f) == s.filter_map(dummy).insert(f(x)));
    assert(s.filter_map(dummy) == s.map(f));
}

} // verus!