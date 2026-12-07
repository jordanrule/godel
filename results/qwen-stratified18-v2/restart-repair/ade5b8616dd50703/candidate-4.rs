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
    if bools_end == bools_start {
        // Base case: no elements to process
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(bools.push(Option::None).take(bools_end as int).len() == bools.take(bools_end as int).len());
        assert(bools.push(Option::None).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
        assert(bools.push(Option::None).drop_last().len() == bools.len());
        assert(bools.push(Option::None).drop_last() == bools);
        assert(bools.push(Option::None).contains(Option::None) == true);
        assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
        assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()));
    } else {
        // Inductive case
        let last_bool = bools[bools_end - 1];
        if last_bool.is_Some() {
            // The last element in bools is Some(id), so we need to check that the last element
            // in rids also matches this id.
            assert(bools_end > bools_start);
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == last_bool.get_Some_0());
            assert(bools.push(Option::None).len() == bools.len() + 1);
            assert(bools.push(Option::None).take((bools_end - 1) as int) == bools.take((bools_end - 1) as int));
            assert(bools.push(Option::None).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
            assert(bools.push(Option::None).drop_last().len() == bools.len());
            assert(bools.push(Option::None).drop_last() == bools);
            assert(bools.push(Option::None).contains(Option::None) == true);
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()));
            rids_match_add_none(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat);
        } else {
            // The last element in bools is None, so we should not affect the matching of rids.
            assert(bools.push(Option::None).len() == bools.len() + 1);
            assert(bools.push(Option::None).take((bools_end - 1) as int) == bools.take((bools_end - 1) as int));
            assert(bools.push(Option::None).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
            assert(bools.push(Option::None).drop_last().len() == bools.len());
            assert(bools.push(Option::None).drop_last() == bools);
            assert(bools.push(Option::None).contains(Option::None) == true);
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()));
            rids_match_add_none(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end);
        }
    }
}

}