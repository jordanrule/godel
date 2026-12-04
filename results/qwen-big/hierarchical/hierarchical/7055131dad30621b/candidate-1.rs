use vstd::prelude::*;

fn main() {}

verus!{

/* Seq::filter is an opaque function and needs to be revealed */ 

proof fn godel_subgoal_0<A>(s: Seq<A>, e: A, pred: spec_fn(A) -> bool)
    ensures s.push(e).filter(pred) == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) }
{
    reveal(Seq::filter);
    assert(s.push(e).filter(pred) == if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) });
}

pub proof fn push_filter_and_filter_push<A>(s: Seq<A>, pred: spec_fn(A) -> bool, e: A)
    ensures
        pred(e) ==> s.push(e).filter(pred) == s.filter(pred).push(e),
        !pred(e) ==> s.push(e).filter(pred) == s.filter(pred),
{
    reveal(Seq::filter);
}

}
