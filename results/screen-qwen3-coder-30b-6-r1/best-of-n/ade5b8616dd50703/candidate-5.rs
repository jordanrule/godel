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
    assert(bools_end == bools_start || bools[bools_end - 1].is_Some() || !bools[bools_end - 1].is_Some());
    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let new_bools = bools.push(Option::None);
        let last_idx = (bools_end - 1) as nat;
        if bools[last_idx].is_Some() {
            // Case where the last element was Some(_)
            assert(new_bools[last_idx].is_Some());
            assert(new_bools[last_idx] == bools[last_idx]);
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids[rids_end - 1] == new_bools[last_idx].get_Some_0());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(new_bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case where the last element was None
            assert(!new_bools[last_idx].is_Some());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(new_bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
