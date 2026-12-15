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
        // Base case: empty sequence
        assert(new_bools == bools.push(Option::Some(rid)));
        assert(new_rids == rids.push(rid));
        assert(new_bools.len() == bools.len() + 1);
        assert(new_rids.len() == rids.len() + 1);
        assert(new_bools_start == bools_start);
        assert(new_rids_start == rids_start);
        assert(new_bools_end == bools_end);
        assert(new_rids_end == rids_end);
        assert(new_bools_end == new_bools_start);
        assert(new_rids_end == new_rids_start);
    } else {
        // Recursive case
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        
        if last_bool.is_Some() {
            assert(last_bool.get_Some_0() == last_rid);
            // The recursive call should hold due to the assumption
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
                rid,
            );
            // Now we need to check the base case for the new sequence
            assert(new_bools == bools.push(Option::Some(rid)));
            assert(new_rids == rids.push(rid));
            assert(new_bools[bools_end] == Option::Some(rid));
            assert(new_rids[rids_end] == rid);
        } else {
            // No matching rid, so just recurse
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end,
                rid,
            );
        }
    }
}


}
