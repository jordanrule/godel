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
        // Base case: empty range, so the result should also be empty
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let new_bools = bools.push(Option::None);
        let last_idx = (bools_end - 1) as int;
        let last_elem = bools.spec_index(last_idx);
        
        // Case analysis on whether the last element in bools is Some or None
        if matches!(last_elem, Option::Some(_)) {
            // The last element was Some(id), so we must check if the last element in new_bools is also Some(id)
            // and that the prefix matches
            assert(new_bools.spec_index(last_idx) == last_elem);
            assert(matches!(new_bools.spec_index(last_idx), Option::Some(_)));
            assert(match last_elem {
                Option::Some(id) => {
                    let new_last_elem = new_bools.spec_index(last_idx);
                    match new_last_elem {
                        Option::Some(id2) => id2 == id,
                        _ => false,
                    }
                },
                _ => false,
            });
            assert(rids[rids_end - 1] == last_elem.get_Some_0()); // This line is now unreachable but kept for clarity
            
            // Recursive call preserves the match
            rids_match_add_none(bools, rids, bools_start, last_idx as nat, rids_start, (rids_end - 1) as nat);
            assert(rids_match(new_bools, rids, bools_start, last_idx as nat, rids_start, (rids_end - 1) as nat));
        } else {
            // The last element was None, so it remains None in new_bools
            // The recursive call is unchanged from the original
            rids_match_add_none(bools, rids, bools_start, last_idx as nat, rids_start, rids_end);
            assert(rids_match(new_bools, rids, bools_start, last_idx as nat, rids_start, rids_end));
        }
    }
}


}
