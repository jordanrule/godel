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
    let filtered_push = s.push(e).filter(pred);
    let push_filtered = if pred(e) { s.filter(pred).push(e) } else { s.filter(pred) };
    assert(filtered_push =~= push_filtered);
    assert(filtered_push == s.filter(pred).push(e) <==> pred(e));
    assert(filtered_push == s.filter(pred) <==> !pred(e));
}

}
