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
            // s.push(e).filter(pred) should equal s.filter(pred).push(e)
            // We use lemma_filter_push to show this equality
            lemma_filter_push(s, e, pred);
            // The lemma tells us that s.push(e).filter(pred) equals
            // if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) }
            // Since pred(e) is true, we get the first branch.
            // So s.push(e).filter(pred) == s.filter(pred).push(e)
        } else {
            // Case 2: pred(e) is false
            // s.push(e).filter(pred) should equal s.filter(pred)
            // Again, use lemma_filter_push
            lemma_filter_push(s, e, pred);
            // Since pred(e) is false, we get the second branch.
            // So s.push(e).filter(pred) == s.filter(pred)
        }
    }
}

}
