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
        return;
    }

    let last_idx = (bools_end - 1) as nat;
    let last_elem = bools[last_idx];

    if last_elem.is_Some() {
        // Case 1: Last element is Some(id)
        reveal(rids_match);
        let id = last_elem.get_Some_0();
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
        assert(rids[rids_end - 1] == id);
        assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
        assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end - 1));
        assert(rids[rids_end - 1] == id);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Case 2: Last element is None
        reveal(rids_match);
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
        assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
        assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end));
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
