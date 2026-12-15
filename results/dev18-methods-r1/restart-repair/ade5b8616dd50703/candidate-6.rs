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
        // Base case: empty sequence
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_new = bools.push(Option::None);

        if bools[last_idx].is_Some() {
            // The last element in bools is Some(id), so we must check that it matches
            // the last element in rids (and the rest recursively)
            assert(bools_new[last_idx] === bools[last_idx]);
            assert(bools_new[last_idx].get_Some_0() === bools[last_idx].get_Some_0());

            // Check that the last element of rids matches the last element of bools
            assert(rids[rids_end - 1] === bools[last_idx].get_Some_0());

            // Recursively verify the prefix
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end - 1);
        } else {
            // The last element in bools is None, so it doesn't affect rids matching
            // Just recursively verify the prefix
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
        }

        // Now show that the overall property holds for bools.push(None)
        reveal(rids_match);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
