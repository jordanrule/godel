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
            // We want to show s.push(e).filter(pred) == s.filter(pred).push(e)
            // Using lemma_filter_push with the trigger s.push(e).filter(pred)
            lemma_filter_push(s, e, pred);
            // From lemma_filter_push, we know:
            // s.push(e).filter(pred) == s.filter(pred).push(e)
            // So we are done in this case.
        } else {
            // Case 2: pred(e) is false
            // We want to show s.push(e).filter(pred) == s.filter(pred)
            // Since pred(e) is false, e is not included in s.push(e).filter(pred)
            // So s.push(e).filter(pred) == s.filter(pred)
            lemma_filter_push(s, e, pred);
            // The result of filtering s.push(e) with pred is the same as filtering s with pred
            // because e is not included due to pred(e) being false
            assert(s.push(e).filter(pred) == s.filter(pred));
        }
    }
}

}
