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
    assert(bools_end == bools_start || bools[bools_end - 1].is_Some() ==> rids_end > rids_start);
    if bools_end != bools_start {
        let last_bool = bools[bools_end - 1];
        if last_bool.is_Some() {
            assert(last_bool.get_Some_0() == bools[bools_end - 1].get_Some_0());
            assert(rids[rids_end - 1] == last_bool.get_Some_0());
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
        } else {
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end));
        }
    }
    // The base case where bools_end == bools_start
    assert(rids_end == rids_start);
}


}
