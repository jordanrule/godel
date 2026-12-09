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
    let bools_end_minus_1 = (bools_end - 1) as nat;
    let rids_end_minus_1 = (rids_end - 1) as nat;

    // Case analysis on whether the last element of bools is Some(rid)
    assert(bools[bools_end_minus_1] === Option::Some(rid) ==> bools_pushed[bools_end as int] === Option::Some(rid));
    assert(bools[bools_end_minus_1] === Option::Some(rid) ==> rids[rids_end_minus_1 as int] === rid);

    if bools[bools_end_minus_1] matches Option::Some(_) {
        // The last element of bools is Some(rid)
        assert(bools_pushed[bools_end as int] === Option::Some(rid));
        assert(rids_pushed[rids_end as int] === rid);
        assert(rids_match(bools_pushed, rids_pushed, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element of bools is None
        assert(bools_pushed[bools_end as int] === Option::None);
        assert(rids_match(bools_pushed, rids_pushed, bools_start, bools_end, rids_start, rids_end));
    }
}


}
