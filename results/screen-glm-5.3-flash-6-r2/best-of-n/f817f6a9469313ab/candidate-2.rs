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
    let bools2 = bools.push(Option::Some(rid));
    let rids2 = rids.push(rid);
    assert forall|i: nat| i < bools.len() implies #[trigger] bools2[i] == bools[i] by {
        assert(bools2.len() == bools.len() + 1);
        assert(bools2.update(bools.len(), Option::Some(rid)) =~= bools2);
    }
    assert forall|i: nat| i < rids.len() implies #[trigger] rids2[i] == rids[i] by {
        assert(rids2.len() == rids.len() + 1);
        assert(rids2.update(rids.len(), rid) =~= rids2);
    }
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(bools2[bools.len()] == Option::Some(rid));
        assert(rids2[rids.len()] == rid);
        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
            assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
            assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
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
let bools2 = bools.push(Option::Some(rid));
    let rids2 = rids.push(rid);
    assert forall|i: nat| i < bools.len() implies #[trigger] bools2[i as int] == bools[i as int] by {
        assert(bools2.len() == bools.len() + 1);
        assert(bools2.update(bools.len() as int, Option::Some(rid)) =~= bools2);
    }
    assert forall|i: nat| i < rids.len() implies #[trigger] rids2[i as int] == rids[i as int] by {
        assert(rids2.len() == rids.len() + 1);
        assert(rids2.update(rids.len() as int, rid) =~= rids2);
    }
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(bools2[bools.len() as int] == Option::Some(rid));
        assert(rids2[rids.len() as int] == rid);
        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
            assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            rids_match_add_rid_aux(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
            assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
