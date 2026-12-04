use vstd::prelude::*;
use vstd::seq_lib::group_seq_properties;
use vstd::seq_lib::lemma_filter_push;

fn main() {}

verus!{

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
            // By lemma_filter_push, we know:
            // s.push(e).filter(pred) == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) }
            // Since pred(e) is true, this simplifies to s.filter(pred).push(e)
            lemma_filter_push(s, e, pred);
        }
    } else {
        // Case 2: pred(e) is false
        // We want to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // By lemma_filter_push, we know:
            // s.push(e).filter(pred) == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) }
            // Since pred(e) is false, this simplifies to s.filter(pred)
            lemma_filter_push(s, e, pred);
        }
    }
}

}