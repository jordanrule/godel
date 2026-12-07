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

    if bools_end_new == bools_start_new {
        // Base case: empty range
        assert(bools_pushed == bools);
        assert(rids_pushed == rids);
        assert(rids_match(bools_pushed, rids_pushed, bools_start_new, bools_end_new, rids_start_new, rids_end_new));
    } else {
        let bools_end_pred = (bools_end_new - 1) as nat;
        let rids_end_pred = (rids_end_new - 1) as nat;

        // Case split on whether the last element in bools is Some(rid)
        if let Option::Some(last_rid) = bools[bools_end_pred as int] {
            // The last element in bools is Some(rid), so the last element in rids should be rid
            assert(last_rid == rid);
            assert(rids[rids_end_pred as int] == rid);
            assert(rids_pushed[rids_end_new - 1] == rid);
            assert(bools_pushed[bools_end_new - 1] == Option::Some(rid));
            assert(rids_match(
                bools_pushed,
                rids_pushed,
                bools_start_new,
                bools_end_new,
                rids_start_new,
                rids_end_new,
            ));
        } else {
            // The last element in bools is None, so we should match the same subsequence
            assert(rids_match(
                bools_pushed,
                rids_pushed,
                bools_start_new,
                bools_end_new,
                rids_start_new,
                rids_end_new,
            ));
        }
    }
}


}
