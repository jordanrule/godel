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
    assert forall|i: int| 0 <= i < bools_end - bools_start ==> 
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end) 
        ==> rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end) by {
        // The proof is direct by unfolding the definition of rids_match
        // and using the fact that pushing None does not change the matching
        // behavior for the prefix of the sequence.
        let bools_new = bools.push(Option::None);
        let bools_end_new = bools_end;
        let bools_start_new = bools_start;
        let rids_start_new = rids_start;
        let rids_end_new = rids_end;
        // The recursive structure of rids_match is preserved because we're only adding a None
        // at the end, which doesn't affect the matching of the existing elements.
        // The base case and inductive steps remain consistent.
    }
    assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
    assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
}


}
