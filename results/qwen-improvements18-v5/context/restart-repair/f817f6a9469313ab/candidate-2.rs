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
    let new_bools = bools.push(Option::Some(rid));
    let new_rids = rids.push(rid);
    assert(new_bools.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len() + 1);
    assert(new_rids.len() == rids.len() + 1);
    assert(new_bools.len() == bools.len() + 1);
    assert forall|i| #![trigger new_bools[i]] 0 <= i < new_bools.len() ==> new_bools[i].is_Some() <==> bools[i].is_Some() || i == new_bools.len() - 1 && new_bools[i].is_Some() by {
        if i < bools.len() {
            assert(new_bools[i] == bools[i]);
        } else {
            assert(new_bools[i] == Option::Some(rid));
        }
    }
    assert forall|i| #![trigger new_rids[i]] 0 <= i < new_rids.len() ==> new_rids[i] == rids[i] || i == new_rids.len() - 1 && new_rids[i] == rid by {
        if i < rids.len() {
            assert(new_rids[i] == rids[i]);
        } else {
            assert(new_rids[i] == rid);
        }
    }
    assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
}


}
