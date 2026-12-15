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

pub proof fn rids_match_add_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
{
    reveal(rids_match);
    let new_bools = bools.push(Option::None);
    assert(new_bools.len() == bools.len() + 1);
    
    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_end == rids_start);
        assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case
        let last_idx = (bools_end - 1) as nat;
        let new_last_idx = (bools_end - 1) as nat;
        
        // Use lemma to show that the last element of new_bools is None
        assert(new_bools[new_last_idx] === Option::None);
        
        // Check whether the last element of bools was Some
        if bools[last_idx].is_Some() {
            // The last element of bools was Some, so we must check the rids match
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            
            // Now prove that the subproblem matches the recursive call
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end - 1);
            
            // Use the fact that rids_match holds for the prefix
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element of bools was None, so it's unchanged in the recursive call
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
