use vstd::prelude::*;

fn main() {}

verus!{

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
            assert(s.push(e).filter(pred) == s.filter(pred).push(e)) by {
                vstd::seq_lib::lemma_filter_push(s, e, pred);
            }
        } else {
            // Case 2: pred(e) is false
            // s.push(e).filter(pred) should equal s.filter(pred)
            // Again, use lemma_filter_push
            assert(s.push(e).filter(pred) == s.filter(pred)) by {
                vstd::seq_lib::lemma_filter_push(s, e, pred);
            }
        }
    }
}

}