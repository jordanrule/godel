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
    if pred(e) {
        // Case: pred(e) is true
        // We need to show s.push(e).filter(pred) == s.filter(pred).push(e)
        assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
            // Use lemma_filter_push to relate the two expressions
            lemma_filter_push(s, e, pred);
        }
    } else {
        // Case: pred(e) is false
        // We need to show s.push(e).filter(pred) == s.filter(pred)
        assert(s.push(e).filter(pred) == s.filter(pred)) by {
            // Use lemma_all_neg_filter_empty to show that filtering with a predicate
            // that fails for all elements in s results in an empty sequence
            // But here, we're filtering s.push(e) with pred, where pred(e) is false.
            // So the result should be the same as filtering s with pred.
            lemma_filter_push(s, e, pred);
            // The element e is not included in the filtered result because pred(e) is false
            // Therefore, s.push(e).filter(pred) equals s.filter(pred)
            assert(s.push(e).filter(pred) == s.filter(pred));
        }
    }
}

}
