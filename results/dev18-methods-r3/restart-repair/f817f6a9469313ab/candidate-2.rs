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
    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);
    let bools_end_new = bools_end;
    let rids_end_new = rids_end;
    
    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end_new, rids_start, rids_end_new));
    } else {
        // Recursive case
        let bools_end_prev = (bools_end - 1) as nat;
        let rids_end_prev = (rids_end - 1) as nat;
        let bools_prev = bools.skip(0).take(bools_end_prev as int);
        let rids_prev = rids.skip(0).take(rids_end_prev as int);

        if matches!(bools[bools_end - 1], Option::Some(_)) {
            // The last element of bools is Some(rid)
            assert(bools_new[bools_end_new - 1] === Option::Some(rid));
            assert(rids_new[rids_end_new - 1] === rid);
            assert(rids_match(bools_prev, rids_prev, bools_start, bools_end_prev, rids_start, rids_end_prev));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_new, rids_start, rids_end_new));
        } else {
            // The last element of bools is None
            assert(bools_new[bools_end_new - 1] === Option::None);
            assert(rids_new[rids_end_new - 1] === rids[rids_end - 1]);
            assert(rids_match(bools_prev, rids_prev, bools_start, bools_end_prev, rids_start, rids_end_prev));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_new, rids_start, rids_end_new));
        }
    }
}


}
