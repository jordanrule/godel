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
            // Use lemma_filter_push to relate the two sequences
            assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
                vstd::seq_lib::lemma_filter_push(s, e, pred);
            }
            // Use lemma_all_push to show that s.push(e) still satisfies pred for all elements in s
            assert(s.push(e).all(pred)) by {
                vstd::seq_lib::lemma_all_push(s, pred, e);
            }
        }
    } else {
        // Case 2: pred(e) is false
        // We need to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Use lemma_filter_push to relate the two sequences
            assert(s.push(e).filter(pred) == s.filter(pred)) by {
                vstd::seq_lib::lemma_filter_push(s, e, pred);
            }
        }
    }
}

}