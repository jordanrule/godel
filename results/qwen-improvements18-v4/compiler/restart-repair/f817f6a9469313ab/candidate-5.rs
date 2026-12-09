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
    if bools_end == bools_start {
        assert(new_bools === bools);
        assert(new_rids === rids);
        assert(new_bools.filter(|x| x.is_some()) === bools.filter(|x| x.is_some()));
        assert(new_rids.filter(|x| true) === rids.filter(|x| true));
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        if bools[last_idx].is_some() {
            let rid_last = bools[last_idx].get_some();
            assert(new_bools[last_idx] === bools[last_idx]);
            assert(new_rids[rids_end - 1] === rids[rids_end - 1]);
            assert(new_bools[last_idx] === Option::Some(rid_last));
            assert(new_rids[rids_end - 1] === rid_last);
            assert(new_bools === bools.push(Option::Some(rid)));
            assert(new_rids === rids.push(rid));
            assert(new_bools.filter(|x| x.is_some()) === bools.filter(|x| x.is_some()).push(Option::Some(rid)));
            assert(new_rids.filter(|x| true) === rids.filter(|x| true).push(rid));
            assert(rids_match(new_bools.drop_last(), new_rids.drop_last(), bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(new_bools === bools.push(Option::Some(rid)));
            assert(new_rids === rids);
            assert(new_bools.filter(|x| x.is_some()) === bools.filter(|x| x.is_some()));
            assert(new_rids.filter(|x| true) === rids.filter(|x| true));
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
