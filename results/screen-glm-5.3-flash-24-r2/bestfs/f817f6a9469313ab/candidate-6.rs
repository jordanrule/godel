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
    let bools2 = bools.push(Option::Some(rid));
    let rids2 = rids.push(rid);
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(bools_start < bools_end);
        assert(bools_end >= 1);
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
        assert(bools2[bools_end - 1] == bools[bools_end - 1]);
        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids_end >= 1);
            assert(rids2[rids_end - 1] == rids[rids_end - 1]);
            assert(0 <= bools_start <= (bools_end - 1) as nat <= bools.len());
            assert(0 <= rids_start <= (rids_end - 1) as nat <= rids.len());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            rids_match_add_rid(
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
            assert(0 <= bools_start <= (bools_end - 1) as nat <= bools.len());
            assert(0 <= rids_start <= rids_end <= rids.len());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            rids_match_add_rid(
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
