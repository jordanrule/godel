use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    
    if pred(e) {
        // Case 1: pred(e) is true
        // We need to show s.push(e).filter(pred) == s.filter(pred).push(e)
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            // Use the lemma from vstd::seq_lib directly
            vstd::seq_lib::lemma_filter_push(s, e, pred);
        }
    } else {
        // Case 2: pred(e) is false
        // We need to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Use the lemma from vstd::seq_lib directly
            vstd::seq_lib::lemma_filter_push(s, e, pred);
        }
    }
}

}