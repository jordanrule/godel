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

pub proof fn rids_match_add_rid_aux(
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
    decreases bools_end - bools_start,
{
    let pushed_bools = bools.push(Option::Some(rid));
    let pushed_rids = rids.push(rid);
    assert(pushed_bools.len() == bools.len() + 1);
    assert(pushed_rids.len() == rids.len() + 1);
    assert forall|i: nat| i < bools.len() implies #[trigger] pushed_bools[i] == bools[i] by {
        assert(pushed_bools[i] == bools[i]);
    }
    assert forall|i: nat| i < rids.len() implies #[trigger] pushed_rids[i] == rids[i] by {
        assert(pushed_rids[i] == rids[i]);
    }
    assert(pushed_bools[bools.len()] == Option::Some(rid));
    assert(pushed_rids[rids.len()] == rid);
    if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        assert(bools_end >= 1);
        assert(bools_end - 1 < bools.len());
        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids_end - 1 < rids.len());
            assert(pushed_bools[bools_end - 1] == bools[bools_end - 1]);
            assert(pushed_rids[rids_end - 1] == rids[rids_end - 1]);
            assert(pushed_rids[rids_end - 1] == pushed_bools[bools_end - 1].get_Some_0());
            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
        } else {
            assert(pushed_bools[bools_end - 1] == bools[bools_end - 1]);
            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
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
    rids_match_add_rid_aux(bools, rids, bools_start, bools_end, rids_start, rids_end, rid);
}


}
