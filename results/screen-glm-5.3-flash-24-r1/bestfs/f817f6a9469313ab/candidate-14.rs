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
if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        let be = (bools_end - 1) as nat;
        assert(be < bools.len());
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(be < bools.push(Option::Some(rid)).len());
        assert(bools.push(Option::Some(rid))[be] == bools[be]);
        if rids_end > rids_start {
            assert((rids_end - 1) as nat < rids.len());
            assert((rids_end - 1) as nat < rids.push(rid).len());
            assert(rids.push(rid)[(rids_end - 1) as nat] == rids[(rids_end - 1) as nat]);
        }
        if bools[be].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[be].get_Some_0());
            assert(rids_match(bools, rids, bools_start, be, rids_start, (rids_end - 1) as nat));
            rids_match_add_rid(bools, rids, bools_start, be, rids_start, (rids_end - 1) as nat, rid);
            assert(rids.push(rid)[(rids_end - 1) as nat] == bools.push(Option::Some(rid))[be].get_Some_0());
        } else {
            assert(bools.push(Option::Some(rid))[be].is_Some() == bools[be].is_Some());
            assert(!bools.push(Option::Some(rid))[be].is_Some());
            rids_match_add_rid(bools, rids, bools_start, be, rids_start, rids_end, rid);
        }
    }
}


}
