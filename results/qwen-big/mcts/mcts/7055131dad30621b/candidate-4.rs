use vstd::prelude::*;

fn main() {}

verus!{

use vstd::seq_lib::group_seq_properties;
use vstd::seq_lib::lemma_filter_push;

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    broadcast use group_seq_properties;
    
    if pred(e) {
        // Case 1: pred(e) is true
        // We want to show s.push(e).filter(pred) == s.filter(pred).push(e)
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            // Use lemma_filter_push to relate the two sequences
            lemma_filter_push(s, e, pred);
            // Since pred(e) is true, s.push(e).filter(pred) = s.filter(pred).push(e)
            // This is exactly what the lemma says when pred(e) is true
        }
    } else {
        // Case 2: pred(e) is false
        // We want to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Use lemma_filter_push to relate the two sequences
            lemma_filter_push(s, e, pred);
            // Since pred(e) is false, s.push(e).filter(pred) = s.filter(pred)
            // This is exactly what the lemma says when pred(e) is false
        }
    }
}

}