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
        // We want to show s.push(e).filter(pred) == s.filter(pred).push(e)
        // By lemma_filter_push, s.push(e).filter(pred) == s.filter(pred).push(e)
        // This is exactly what we need.
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            reveal(Seq::filter);
            lemma_filter_push(s, e, pred);
        }
    } else {
        // Case 2: pred(e) is false
        // We want to show s.push(e).filter(pred) == s.filter(pred)
        // By lemma_filter_push, s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            reveal(Seq::filter);
            lemma_filter_push(s, e, pred);
        }
    }
}

}