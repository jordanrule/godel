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
    assert(s.push(e).filter(pred) == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) }) by {
        assert forall|i: int| 0 <= i < s.push(e).filter(pred).len() implies pred(s.push(e).filter(pred)[i]) by {
            // Use the lemma from vstd that states: if an element is in the filtered sequence,
            // then it must satisfy the predicate
            vstd::seq_lib::lemma_filter_pred(s.push(e), pred, i);
        }
        // Use the lemma from vstd that relates filter and push operations
        vstd::seq_lib::lemma_filter_push(s, e, pred);
    }
}

}