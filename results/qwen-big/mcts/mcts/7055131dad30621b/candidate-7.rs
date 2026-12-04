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
            // We need to show s.push(e).filter(pred) == s.filter(pred).push(e)
            // Using lemma_filter_push and lemma_all_push
            broadcast use group_seq_properties;
            lemma_filter_push(s, e, pred);
            lemma_all_push(s.filter(pred), pred, e);
            assert(s.push(e).filter(pred) == s.filter(pred).push(e));
        } else {
            // Case 2: pred(e) is false
            // We need to show s.push(e).filter(pred) == s.filter(pred)
            lemma_filter_push(s, e, pred);
            assert(s.push(e).filter(pred) == s.filter(pred));
        }
    }
}

}
