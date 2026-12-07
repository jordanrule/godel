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

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    reveal(rids_match);
    let bools_pushed = bools.push(Option::Some(rid));
    let rids_pushed = rids.push(rid);
    let bools_end_new = bools_end;
    let rids_end_new = rids_end;
    let bools_start_new = bools_start;
    let rids_start_new = rids_start;

    // Case analysis on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        // The last element of bools is Some(rid), so we need to check the matching condition
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(bools_pushed[bools_end_new] == Option::Some(rid));
        assert(rids_pushed[rids_end_new] == rid);
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
        // Now we unfold the definition of rids_match on the new sequences
        assert(rids_match(bools_pushed, rids_pushed, bools_start_new, bools_end_new, rids_start_new, rids_end_new));
    } else {
        // The last element of bools is None, so the match continues without consuming an element from rids
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
        // Now we unfold the definition of rids_match on the new sequences
        assert(rids_match(bools_pushed, rids_pushed, bools_start_new, bools_end_new, rids_start_new, rids_end_new));
    }
}


}
