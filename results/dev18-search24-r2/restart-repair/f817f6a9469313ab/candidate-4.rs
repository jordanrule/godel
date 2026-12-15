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
    let bools_end_new = bools_end as nat;
    let rids_end_new = rids_end as nat;

    assert(new_bools.len() == bools.len() + 1);
    assert(new_rids.len() == rids.len() + 1);

    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools == bools);
        assert(new_rids == rids);
        assert(new_bools.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
        assert(new_rids.filter(|x: ReqId| true).len() == rids.filter(|x: ReqId| true).len());
        assert(rids_match(new_bools, new_rids, bools_start, bools_end_new, rids_start, rids_end_new));
    } else {
        // Inductive step
        assert(bools_end_new > bools_start);
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];

        if last_bool.is_Some() {
            // The last element was Some(rid), so we check that it matches
            assert(last_bool.get_Some_0() == last_rid);
            assert(new_bools[bools_end_new - 1] == Option::Some(rid));
            assert(new_rids[rids_end_new - 1] == rid);
            assert(new_bools.take(bools_end_new - 1) == bools.take(bools_end - 1));
            assert(new_rids.take(rids_end_new - 1) == rids.take(rids_end - 1));

            // Recursive call
            rids_match_add_rid(
                bools.take(bools_end - 1),
                rids.take(rids_end - 1),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
            assert(rids_match(new_bools.take(bools_end_new - 1), new_rids.take(rids_end_new - 1), bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
            
            // Fix the range indexing issue
            let start_idx = (bools_end_new - 1) as int;
            let end_idx = bools_end_new as int;
            assert(new_bools.skip(bools_end_new - 1) == new_bools.take(end_idx as int).skip(start_idx));
            assert(new_rids.skip(rids_end_new - 1) == new_rids.take(rids_end_new as int).skip(rids_end_new - 1));
            
            assert(rids_match(new_bools, new_rids, bools_start, bools_end_new, rids_start, rids_end_new));
        } else {
            // The last element was None
            assert(new_bools[bools_end_new - 1] == Option::None);
            assert(new_rids[rids_end_new - 1] == rid);
            assert(new_bools.take(bools_end_new - 1) == bools.take(bools_end - 1));
            assert(new_rids.take(rids_end_new - 1) == rids.take(rids_end - 1));

            // Recursive call
            rids_match_add_rid(
                bools.take(bools_end - 1),
                rids.take(rids_end - 1),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
            assert(rids_match(new_bools.take(bools_end_new - 1), new_rids.take(rids_end_new - 1), bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            
            // Fix the range indexing issue
            let start_idx = (bools_end_new - 1) as int;
            let end_idx = bools_end_new as int;
            assert(new_bools.skip(bools_end_new - 1) == new_bools.take(end_idx as int).skip(start_idx));
            assert(new_rids.skip(rids_end_new - 1) == new_rids.take(rids_end_new as int).skip(rids_end_new - 1));
            
            assert(rids_match(new_bools, new_rids, bools_start, bools_end_new, rids_start, rids_end_new));
        }
    }
}

}