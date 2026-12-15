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
        // Base case: both ranges are empty
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(rids.len() == rids.len());
        assert(rids_end == rids_start);
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if matches!(last_bool, Option::Some(_)) {
            // The last element of bools is Some(id)
            assert(bools.push(Option::None)[last_idx as int] == last_bool);
            assert(bools.push(Option::None)[bools_end as int - 1] == Option::None);
            // The last element of bools.push(Option::None) is None, so we do not match it
            // We must show that rids_match holds without the last element of bools
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            // Now we unfold the definition of rids_match with the new parameters
            reveal(rids_match);
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element of bools is None
            assert(bools.push(Option::None)[last_idx as int] == last_bool);
            assert(bools.push(Option::None)[bools_end as int - 1] == Option::None);
            // We must show that rids_match holds without the last element of bools
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            reveal(rids_match);
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
