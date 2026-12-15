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
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_new = bools.push(Option::None);
        let bools_new_last = bools_new[last_idx];
        let bools_last = bools[last_idx];
        
        // Case analysis on whether the last element in bools is Some
        if matches!(bools_last, Some(_)) {
            // The last element in bools was Some(id), so it should match the last id in rids
            assert(bools_new_last == Option::None);
            assert(!matches!(bools_new_last, Some(_)));
            
            // Now we must verify that the prefix still matches
            // The key insight is that the last element being None doesn't affect the matching of the prefix
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
            
            // By the inductive hypothesis, we have the required property for the prefix
            // The suffix from last_idx to bools_end remains unchanged except for the added None
            // So we can proceed by unfolding the recursive call correctly
            
            reveal(rids_match);
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools was None, so adding another None doesn't change anything
            assert(bools_new_last == Option::None);
            assert(!matches!(bools_new_last, Some(_)));
            
            // Inductive step: the prefix without the last element matches
            reveal(rids_match);
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
