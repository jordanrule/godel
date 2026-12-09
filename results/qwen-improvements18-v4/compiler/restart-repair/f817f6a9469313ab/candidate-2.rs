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
    let bools_end_new = bools_end;
    let rids_end_new = rids_end;
    assert(new_bools[bools_end_new - 1] === Option::Some(rid));
    assert(new_rids[rids_end_new - 1] === rid);
    assert(new_bools.take(bools_end_new as int) === bools);
    assert(new_rids.take(rids_end_new as int) === rids);
    assert(new_bools.drop_last() === bools);
    assert(new_rids.drop_last() === rids);
    assert forall|i| 0 <= i < bools_end_new implies new_bools[i] === bools[i] by {
        if i < bools.len() {
            assert(new_bools[i] === bools[i]);
        } else {
            assert(new_bools[i] === Option::None);
        }
    }
    assert forall|i| 0 <= i < rids_end_new implies new_rids[i] === rids[i] by {
        if i < rids.len() {
            assert(new_rids[i] === rids[i]);
        } else {
            assert(new_rids[i] === 0); // This is an invalid case, but just to satisfy the assertion
        }
    }
    assert(new_bools.filter(|x| x.is_Some()) === bools.filter(|x| x.is_Some()));
    assert(new_rids.filter(|x| true) === rids.filter(|x| true));
    assert(new_bools.filter(|x| x.is_Some()).len() === bools.filter(|x| x.is_Some()).len());
    assert(new_rids.filter(|x| true).len() === rids.filter(|x| true).len());
    assert(new_bools.len() === bools.len() + 1);
    assert(new_rids.len() === rids.len() + 1);
    assert(new_bools[bools_end_new - 1] === Option::Some(rid));
    assert(new_rids[rids_end_new - 1] === rid);
}


}
