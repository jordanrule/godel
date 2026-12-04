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
    let filtered_s = s.filter(pred);
    let filtered_s_push_e = filtered_s.push(e);
    let push_e_filtered = s.push(e).filter(pred);
    
    // Prove the length relationship using lemma_filter_len_push
    assert(push_e_filtered.len() == filtered_s.len() + (if pred(e) { 1 } else { 0 }));
    
    // Prove the biconditional assertions
    if pred(e) {
        // When pred(e) is true, push_e_filtered should equal filtered_s_push_e
        assert(push_e_filtered =~= filtered_s_push_e);
        assert(push_e_filtered == filtered_s_push_e <==> pred(e));
    } else {
        // When pred(e) is false, push_e_filtered should equal filtered_s
        assert(push_e_filtered =~= filtered_s);
        assert(push_e_filtered == filtered_s <==> !pred(e));
    }
}

}
