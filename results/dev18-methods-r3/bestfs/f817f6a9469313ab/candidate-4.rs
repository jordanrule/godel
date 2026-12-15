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
    let last_bool = bools[bools_end - 1];
    if matches!(last_bool, Option::Some(_)) {
        assert(bools_new[bools_end].is_Some());
        assert(rids_new[rids_end] == bools_new[bools_end].get_Some_0());
        assert(bools_new[bools_end - 1] == bools[bools_end - 1]);
        assert(rids_new[rids_end - 1] == rids[rids_end - 1]);
        assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
        assert(rids_match(bools_new, rids_new, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(!bools_new[bools_end].is_Some());
        assert(bools_new[bools_end - 1] == bools[bools_end - 1]);
        assert(rids_new[rids_end - 1] == rids[rids_end - 1]);
        assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
        assert(rids_match(bools_new, rids_new, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
