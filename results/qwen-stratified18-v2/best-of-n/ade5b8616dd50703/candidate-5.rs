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
    let last_idx = bools_end - 1;
    if bools_end == bools_start {
        // Base case: empty sequence
        assert(new_bools == bools);
        assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: consider the last element of bools
        if let Option::Some(_) = bools[last_idx] {
            // The last element is Some(id), so we must check that it matches the last rid
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            // Now we verify that appending None does not affect the matching
            assert(new_bools == bools.push(Option::None));
            assert(new_bools.take(bools_end) == bools);
            assert(new_bools[bools_end - 1] == bools[last_idx]);
            assert(new_bools[bools_end] == Option::None);
            // Since bools[bools_end - 1] is Some(id), and we append None,
            // the recursive call preserves the rids_match property
            assert(rids_match(new_bools.take(bools_end), rids, bools_start, bools_end, rids_start, rids_end));
            // The new sequence ends with None, so no new rid is matched
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so no rid is matched
            assert(rids_match(new_bools.take(bools_end), rids, bools_start, bools_end, rids_start, rids_end));
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
