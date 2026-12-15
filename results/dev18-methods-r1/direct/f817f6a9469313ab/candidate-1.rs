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
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        // The last element of bools was Some(_), so we must have matched it already
        // and the new sequence should also match
        assert(new_bools[bools_end - 1].is_Some());
        assert(new_bools[bools_end - 1] == Option::Some(rid));
        assert(new_rids[rids_end - 1] == rid);
        assert(new_rids[rids_end - 1] == new_bools[bools_end - 1].get_Some_0());
        
        // By the inductive hypothesis, we can show that the prefix matches correctly
        // We just need to verify the base case and the inductive step
        
        // Since bools_end > bools_start, we have bools_end - 1 >= bools_start
        // So we can safely call the recursive case
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
            rid,
        );
    } else {
        // The last element of bools was None, so the new sequence is simply the old one
        // extended with a None value, which does not affect the matching property
        // Just need to make sure we are consistent with the base case
        assert(new_bools[bools_end - 1] == Option::None);
    }

    // Now we need to show that the full property holds for the new sequences
    // This is done by unfolding the definition of rids_match
    
    // Case 1: bools_end == bools_start, then both rids_start and rids_end must equal bools_start
    // In that case, both sequences are empty so they match
    if bools_end == bools_start {
        assert(new_bools.len() == bools.len() + 1);
        assert(new_rids.len() == rids.len() + 1);
        assert(new_bools.take(bools_start) =~= bools.take(bools_start));
        assert(new_rids.take(rids_start) =~= rids.take(rids_start));
        assert(new_bools.skip(bools_start) =~= bools.skip(bools_start).push(Option::Some(rid)));
        assert(new_rids.skip(rids_start) =~= rids.skip(rids_start).push(rid));
    } else {
        // Case 2: bools_end > bools_start
        // We unfold the definition of rids_match recursively
        reveal(rids_match);
        if new_bools[bools_end - 1].is_Some() {
            assert(new_rids[rids_end - 1] == new_bools[bools_end - 1].get_Some_0());
            assert(new_bools[bools_end - 1] == Option::Some(rid));
            assert(new_rids[rids_end - 1] == rid);
            
            // We want to show that the recursive call works
            // Let's show that the recursive call preserves the property
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
                rid,
            );
        } else {
            // If the last element is None, nothing changes in the matching part
            // The prefix remains the same, so we just need to ensure that the new elements 
            // do not interfere with the property
            
            // This case doesn't modify any matching pairs, so the property still holds
        }
    }
}


}
