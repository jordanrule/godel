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

pub proof fn rids_match_add_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
{
    reveal(rids_match);
    let bools_new = bools.push(Option::None);
    if bools_end == bools_start {
        assert(bools_new.filter(|x: Option<ReqId>| x.is_Some()).len() == 0);
        assert(rids.filter(|x: ReqId| x.is_Some()).len() == 0);
        assert(bools_new.take(bools_end as int).filter(|x: Option<ReqId>| x.is_Some()).len() == 0);
        assert(rids.take(rids_end as int).filter(|x: ReqId| x.is_Some()).len() == 0);
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_elem = bools[last_idx];
        if last_elem.is_Some() {
            assert(bools_new[last_idx] === last_elem);
            assert(bools_new[last_idx].is_Some());
            assert(bools_new[last_idx].get_Some_0() === last_elem.get_Some_0());
            assert(rids[rids_end - 1] == last_elem.get_Some_0());
            assert(bools_new.take(last_idx as int).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.take(last_idx as int).filter(|x: Option<ReqId>| x.is_Some()).len());
            assert(rids.take((rids_end - 1) as int).filter(|x: ReqId| x.is_Some()).len() == rids.take(rids_end as int).filter(|x: ReqId| x.is_Some()).len() - 1);
            assert(rids[rids_end - 1] == bools_new[last_idx].get_Some_0());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end - 1));
        } else {
            assert(!last_elem.is_Some());
            assert(bools_new.take(last_idx as int).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.take(last_idx as int).filter(|x: Option<ReqId>| x.is_Some()).len());
            assert(rids.take(rids_end as int).filter(|x: ReqId| x.is_Some()).len() == rids.take(rids_end as int).filter(|x: ReqId| x.is_Some()).len());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
        }
    }
}


}
