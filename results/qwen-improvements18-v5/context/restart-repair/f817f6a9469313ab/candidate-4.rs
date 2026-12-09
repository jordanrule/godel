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
        // Base case: empty range
        assert(new_rids == rids);
        assert(new_bools == bools);
        assert(new_rids.len() == rids.len());
        assert(new_bools.len() == bools.len());
        assert(new_rids.drop_last() == rids);
        assert(new_bools.drop_last() == bools);
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        if last_bool.is_Some() {
            // The last element in bools is Some(rid)
            assert(last_bool == Option::Some(last_rid));
            assert(last_rid == bools[bools_end - 1].get_Some_0());
            assert(new_bools[bools_end - 1] == Option::Some(last_rid));
            assert(new_bools[bools_end as int] == Option::Some(rid));
            assert(new_rids[rids_end - 1] == last_rid);
            assert(new_rids[rids_end as int] == rid);
            assert(new_rids == rids.drop_last().push(last_rid).push(rid));
            assert(new_bools == bools.drop_last().push(last_bool).push(Option::Some(rid)));
            assert(new_rids.len() == rids.len() + 1);
            assert(new_bools.len() == bools.len() + 1);
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(new_bools[bools_end - 1] == last_bool);
            assert(new_bools[bools_end as int] == Option::Some(rid));
            assert(new_rids[rids_end - 1] == last_rid);
            assert(new_rids[rids_end as int] == rid);
            assert(new_rids == rids.drop_last().push(last_rid).push(rid));
            assert(new_bools == bools.drop_last().push(last_bool).push(Option::Some(rid)));
            assert(new_rids.len() == rids.len() + 1);
            assert(new_bools.len() == bools.len() + 1);
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
