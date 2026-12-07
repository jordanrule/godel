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
    let bools_pushed = bools.push(Option::Some(rid));
    let rids_pushed = rids.push(rid);
    let bools_end_new = bools_end;
    let rids_end_new = rids_end;

    reveal(rids_match);
    if bools_end_new == bools_start {
        // Base case: both ranges are empty
        assert(bools_pushed == bools);
        assert(rids_pushed == rids);
        assert(rids_match(bools_pushed, rids_pushed, bools_start, bools_end_new, rids_start, rids_end_new));
    } else {
        // Inductive case
        let bools_end_pred = (bools_end_new - 1) as nat;
        let rids_end_pred = (rids_end_new - 1) as nat;
        assert(bools_pushed[bools_end_new - 1] === Option::Some(rid));
        assert(bools_pushed.drop_last() === bools);
        assert(rids_pushed.drop_last() === rids);
        if bools[bools_end_pred].is_some() {
            assert(rids[rids_end_pred] === bools[bools_end_pred].get_Some_0());
            assert(rids_match(bools_pushed, rids_pushed, bools_start, bools_end_new, rids_start, rids_end_new) == true);
        } else {
            assert(rids_match(bools_pushed, rids_pushed, bools_start, bools_end_new, rids_start, rids_end_new) == true);
        }
    }
}


}
