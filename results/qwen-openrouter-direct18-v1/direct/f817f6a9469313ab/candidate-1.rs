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
    let new_bools = bools.push(Option::Some(rid));
    let new_rids = rids.push(rid);
    
    // Case analysis on whether the last element of bools is Some
    if bools[bools_end - 1].is_Some() {
        // If the last element of bools was Some, then we're adding another Some
        // The rids_match condition should hold because both sequences get extended by the same value
        assert(new_rids.contains(rid)) by {
            reveal(vstd::seq_lib::lemma_seq_contains_after_push);
            lemma_seq_contains_after_push(rids, rid, rid);
        }
        
        // Now we check that the recursive case holds
        let old_bools = bools;
        let old_rids = rids;
        
        // We have:
        // - bools[bools_end - 1] is Some(rid)
        // - rids[rids_end - 1] == rid (from the precondition)
        // - rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
        
        // After pushing, we must show:
        // rids_match(bools.push(Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end)
        // which reduces to checking:
        // 1. rids_end == rids_start (base case)
        // 2. bools[bools_end - 1] == Some(rid) => rids[rids_end - 1] == rid && rids_match(...)
        // 3. Otherwise just rids_match(...)
        
        // In our case, since bools[bools_end - 1] is Some, we need to verify:
        // rids[rids_end - 1] == rid (which is true from the precondition)
        // and recursively that rids_match(...) holds with smaller indices
        
        // The recursive call is valid because bools_end - 1 < bools_end
        assert(rids_match(
            old_bools,
            old_rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
        ));
        
        // Apply the lemma for the base case
        if bools_end == bools_start + 1 {
            // Base case: bools_start == bools_end - 1
            assert(rids_end == rids_start + 1);
        } else {
            // Recursive step
            assert(rids_match(
                new_bools,
                new_rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    } else {
        // If the last element of bools was None, then we're pushing another None
        // So the matching behavior doesn't change, but we must ensure the new sequences match
        // The base case for empty sequences is handled correctly
        
        // The recursive call remains unchanged
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    }
}


}
