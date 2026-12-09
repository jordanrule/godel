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
    let bools_pushed = bools.push(Option::None);
    let bools_end_minus_1 = (bools_end - 1) as nat;
    let rids_end_minus_1 = (rids_end - 1) as nat;

    if bools_end == bools_start {
        // Base case: empty sequence
        assert(bools_pushed == bools);
        assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_bools = bools[bools_end_minus_1 as int];
        if let Some(_) = last_bools {
            // The last element in bools is Some(id)
            assert(bools_pushed[bools_end_minus_1 as int] == last_bools);
            assert(bools_pushed[bools_end as int] == Option::None);
            assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end) == rids_match(bools, rids, bools_start, bools_end_minus_1, rids_start, rids_end_minus_1));
            assert(rids_match(bools, rids, bools_start, bools_end_minus_1, rids_start, rids_end_minus_1));
        } else {
            // The last element in bools is None
            assert(bools_pushed[bools_end_minus_1 as int] == last_bools);
            assert(bools_pushed[bools_end as int] == Option::None);
            assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end) == rids_match(bools, rids, bools_start, bools_end_minus_1, rids_start, rids_end));
            assert(rids_match(bools, rids, bools_start, bools_end_minus_1, rids_start, rids_end));
        }
    }
}


}
