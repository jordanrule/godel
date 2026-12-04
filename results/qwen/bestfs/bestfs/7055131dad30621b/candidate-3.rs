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
    assert(s.push(e).filter(pred) =~= s.filter(pred).push(e)) by {
        if pred(e) {
            // Case 1: pred(e) is true
            // Then s.push(e).filter(pred) should equal s.filter(pred).push(e)
            // Both sequences contain all elements of s that satisfy pred, plus e at the end
            vstd::seq_lib::lemma_filter_push(s, e, pred);
            assert(s.push(e).filter(pred) == s.filter(pred).push(e));
        } else {
            // Case 2: pred(e) is false
            // Then s.push(e).filter(pred) should equal s.filter(pred)
            // e is not included in either sequence
            vstd::seq_lib::lemma_filter_push(s, e, pred);
            assert(s.push(e).filter(pred) == s.filter(pred));
        }
    }
}

}
