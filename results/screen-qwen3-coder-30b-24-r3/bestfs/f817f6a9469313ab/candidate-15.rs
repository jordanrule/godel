use vstd::prelude::*;

fn main() {}
pub type ReqId = nat;

verus!{

// File: exec/utils.rs
pub open spec fn rids_match(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
) -> bool
    decreases bools_end - bools_start,
    when 0 <= bools_start <= bools_end <= bools.len() && 0 <= rids_start <= rids_end <= rids.len()
{
    if bools_end == bools_start {
        rids_end == rids_start
    } else {
        if bools[bools_end - 1].is_Some() {
            &&& rids_end > rids_start
            &&& rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            &&& rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        } else {
            rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end)
        }
    }
}

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    reveal(rids_match);
    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);
    
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step: non-empty range
        let bools_end_prev = (bools_end - 1) as nat;
        let rids_end_prev = (rids_end - 1) as nat;
        
        if bools[bools_end - 1].is_some() {
            // The last element in bools was Some(rid)
            assert(bools_new[bools_end] === Option::Some(rid));
            assert(rids_new[rids_end] === rid);
            
            // Prove that the last element matches
            assert(rids_new[rids_end] == bools_new[bools_end].get_Some_0());
            
            // Recurse on the prefix
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end_prev,
                rid,
            );
            
            // Helper to encapsulate lemma calls with proper triggers
            proof fn helper_lemma_filter_len_push<A>(s: Seq<A>, p: spec_fn(A) -> bool, elem: A) {
                lemma_filter_len_push(s, p, elem);
            }
            
            let p = |x: Option<ReqId>| x.is_some();
            helper_lemma_filter_len_push(bools, p, Option::Some(rid));
            helper_lemma_filter_len_push(rids, |x: ReqId| true, rid);
            
            // Now we can conclude the property holds
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools was None, so it doesn't contribute to matching
            // Recurse on the prefix without changing rids_end
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end,
                rid,
            );
            
            // Helper to encapsulate lemma calls with proper triggers
            proof fn helper_lemma_filter_len_push<A>(s: Seq<A>, p: spec_fn(A) -> bool, elem: A) {
                lemma_filter_len_push(s, p, elem);
            }
            
            let p = |x: Option<ReqId>| x.is_some();
            helper_lemma_filter_len_push(bools, p, Option::Some(rid));
            
            // Now we can conclude the property holds
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
