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
    
    // Case analysis on whether the last element of bools is Some
    if bools[bools_end - 1].is_Some() {
        // The last element of bools is Some, so we must have matched it
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        
        // Now we check that rids_match holds for the new sequences
        // We need to show that rids_match(bools_new, rids_new, ...) holds
        
        // First, we check the base case
        if bools_end == bools_start + 1 {
            assert(rids_end == rids_start + 1);
            assert(rids_new[rids_end] == bools_new[bools_end - 1].get_Some_0());
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Inductive step: use the fact that rids_match holds for smaller ranges
            assert(rids_match(
                bools,
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
            ));
            
            // Apply lemma to relate lengths
            lemma_filter_len_push(bools, |x| x.is_Some(), Option::Some(rid));
            lemma_filter_len_push(rids, |x| true, rid);
            
            // The recursive call to rids_match should hold by induction hypothesis
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
                rid,
            );
            
            // Now we can conclude that rids_match holds for the new sequences
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    } else {
        // The last element of bools is None, so no matching happens
        // We still need to check that rids_match holds for the new sequences
        
        // Apply lemma to relate lengths
        lemma_filter_len_push(bools, |x| x.is_Some(), Option::Some(rid));
        
        // Since the last element of bools was None, adding another None does not affect matching
        // Therefore, we just need to verify that the recursive call works
        if bools_end != bools_start {
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end,
                rid,
            );
        }
        
        // The result should follow from the inductive hypothesis
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
