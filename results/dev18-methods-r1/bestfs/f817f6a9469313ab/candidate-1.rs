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
        assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
        assert(new_rids.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len() + 1);
        assert(new_bools.filter(|x| x.is_Some()).len() == new_rids.filter(|x| x.is_Some()).len());
        assert(new_bools.filter(|x| x.is_Some()).take((bools_end - bools_start) as int) =~= new_rids.filter(|x| x.is_Some()).take((bools_end - bools_start) as int));
    } else {
        if bools[bools_end - 1].is_Some() {
            assert(new_bools[bools_end - 1] == Option::Some(rid));
            assert(new_rids[rids_end - 1] == rid);
            assert(new_bools[bools_end - 1].is_Some());
            assert(new_rids[rids_end - 1] == rid);
            assert(new_bools.filter(|x| x.is_Some()).len() == new_rids.filter(|x| x.is_Some()).len());
            assert(new_bools.filter(|x| x.is_Some()).take((bools_end - 1) as int) =~= new_rids.filter(|x| x.is_Some()).take((bools_end - 1) as int));
            assert(new_bools.filter(|x| x.is_Some()).skip((bools_end - 1) as int) =~= new_rids.filter(|x| x.is_Some()).skip((bools_end - 1) as int));
            assert(new_bools.filter(|x| x.is_Some()).len() == new_rids.filter(|x| x.is_Some()).len());
        } else {
            assert(!new_bools[bools_end - 1].is_Some());
            assert(new_bools.filter(|x| x.is_Some()).len() == new_rids.filter(|x| x.is_Some()).len());
            assert(new_bools.filter(|x| x.is_Some()).take((bools_end - 1) as int) =~= new_rids.filter(|x| x.is_Some()).take((bools_end - 1) as int));
            assert(new_bools.filter(|x| x.is_Some()).skip((bools_end - 1) as int) =~= new_rids.filter(|x| x.is_Some()).skip((bools_end - 1) as int));
        }
    }
}


}
