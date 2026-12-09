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

    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(new_bools == bools);
        assert(new_rids == rids);
        assert(new_bools.filter(|x| x.is_some()) == bools.filter(|x| x.is_some()));
        assert(new_rids.filter(|x| true) == rids.filter(|x| true));
    } else {
        // Recursive case
        let last_bool = bools[bools_end - 1];
        if last_bool.is_some() {
            // The last element in bools is Some(rid)
            assert(new_bools[bools_end - 1] == last_bool);
            assert(new_bools[bools_end as int] == Option::Some(rid));
            assert(new_rids[rids_end as int] == rid);
            assert(new_rids[rids_end - 1] == rids[rids_end - 1]);
            assert(new_bools == bools + Seq::single(Option::Some(rid)));
            assert(new_rids == rids + Seq::single(rid));
            assert(new_bools.filter(|x| x.is_some()) == bools.filter(|x| x.is_some()) + Seq::single(rid));
            assert(new_rids.filter(|x| true) == rids.filter(|x| true) + Seq::single(rid));
            assert(new_bools.take(bools_end_new as int) == bools.take(bools_end as int));
            assert(new_rids.take(rids_end_new as int) == rids.take(rids_end as int));
            assert(new_bools.skip(bools_start) == bools.skip(bools_start));
            assert(new_rids.skip(rids_start) == rids.skip(rids_start));
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(new_bools[bools_end - 1] == last_bool);
            assert(new_bools[bools_end as int] == Option::Some(rid));
            assert(new_rids[rids_end as int] == rid);
            assert(new_bools == bools + Seq::single(Option::Some(rid)));
            assert(new_rids == rids + Seq::single(rid));
            assert(new_bools.take(bools_end_new as int) == bools.take(bools_end as int));
            assert(new_rids.take(rids_end_new as int) == rids.take(rids_end as int));
            assert(new_bools.skip(bools_start) == bools.skip(bools_start));
            assert(new_rids.skip(rids_start) == rids.skip(rids_start));
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
