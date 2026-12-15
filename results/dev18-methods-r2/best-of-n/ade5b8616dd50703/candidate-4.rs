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
    if bools_end == bools_start {
        // Base case: empty sequence, so the property holds trivially
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step: consider the last element of bools
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        let last_rid = rids[rids_end - 1];

        // Case analysis based on whether the last element is Some(_) or None
        if let Some(_) = last_bool {
            // If the last element was Some(id), then we have:
            // 1. rids[rids_end - 1] == id
            // 2. rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1)
            // We want to show rids_match(bools.push(None), rids, bools_start, last_idx, rids_start, rids_end - 1)
            // which is true by the inductive hypothesis since adding None doesn't change prior matching
            reveal(rids_match);
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                (rids_end - 1) as nat,
            );
            // Now we check that the property still holds after pushing None
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // If the last element was None, then it doesn't contribute to the matching.
            // So we just need to ensure that the recursive call is valid.
            reveal(rids_match);
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
            );
            // Since we're appending None to the sequence, and the last element was already None,
            // the condition should hold directly.
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}