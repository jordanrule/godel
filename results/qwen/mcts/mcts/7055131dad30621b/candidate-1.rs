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
    assert forall|b: bool| b ==> (if b { s.push(e).filter(pred) } else { s.push(e).filter(pred) }) == (if b { s.filter(pred).push(e) } else { s.filter(pred) }) by {
        if b {
            // pred(e) is true
            assert(s.push(e).filter(pred) == s.filter(pred).push(e));
        } else {
            // pred(e) is false
            assert(s.push(e).filter(pred) == s.filter(pred));
        }
    }
}

}
