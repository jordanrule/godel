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
        // If it's Some, we must have matched the last rid in rids
        assert(bools[bools_end - 1] == Option::Some(rids[rids_end - 1]));
        assert(rids[rids_end - 1] == rid);
        
        // Now we check that the new sequences match
        // The new bools has one more element which is Some(rid)
        // The new rids has one more element which is rid
        // So we should still have matching elements up to the new last element
        assert(bools_new[bools_end as int] == Option::Some(rid));
        assert(rids_new[rids_end as int] == rid);
        
        // Recursively check that the prefix matches
        rids_match_add_rid(
            bools.drop_last(),
            rids.drop_last(),
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
            rid,
        );
    } else {
        // If it's None, then the last element doesn't contribute to rids
        // So we just need to show the prefix matches
        rids_match_add_rid(
            bools.drop_last(),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
            rid,
        );
    }
}

}