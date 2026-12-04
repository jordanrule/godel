use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */ 

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    let filtered_push = s.push(e).filter(pred);
    let push_filtered = s.filter(pred).push(e);
    assert(filtered_push == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) }) by {
        lemma_filter_push(s, e, pred);
    }
    assert(forall|i: int| 0 <= i < s.filter(pred).len() ==> s.filter(pred)[i] == s.filter(pred)[i]);
    if pred(e) {
        assert(s.push(e).filter(pred) == s.filter(pred).push(e));
    } else {
        assert(s.push(e).filter(pred) == s.filter(pred));
    }
}

}
