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
    assert(s.push(e).filter(pred) == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) });
    assert forall|i| 0 <= i < s.push(e).filter(pred).len() implies s.push(e).filter(pred)[i] == (if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) })[i] by {
        if pred(e) {
            vstd::seq_lib::lemma_filter_pred(s, pred, i);
        }
    }
    if pred(e) {
        assert(s.push(e).filter(pred) == s.filter(pred).push(e));
    } else {
        assert(s.push(e).filter(pred) == s.filter(pred));
    }
}

}
