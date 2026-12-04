use vstd::prelude::*;

fn main() {}

verus!{

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
    let filtered_push = s.push(e).filter(pred);
    let push_filtered = if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) };
    
    if pred(e) {
        // Case 1: pred(e) is true
        // We want to show s.push(e).filter(pred) == s.filter(pred).push(e)
        // By lemma_filter_push, we know:
        // s.push(e).filter(pred) == s.filter(pred).push(e)
        // This is exactly what we want to prove in this case.
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            assert(s.push(e).filter(pred) =~= (s.filter(pred).push(e))) by {
                vstd::seq_lib::lemma_filter_push(s, e, pred);
            }
        }
    } else {
        // Case 2: pred(e) is false
        // We want to show s.push(e).filter(pred) == s.filter(pred)
        // By lemma_filter_push, we know:
        // s.push(e).filter(pred) == s.filter(pred)
        // This is exactly what we want to prove in this case.
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            assert(s.push(e).filter(pred) =~= s.filter(pred)) by {
                vstd::seq_lib::lemma_filter_push(s, e, pred);
            }
        }
    }
}

}