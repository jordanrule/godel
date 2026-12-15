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
    
    assert(new_bools.len() == bools.len() + 1);
    assert(new_rids.len() == rids.len() + 1);

    // Case analysis on whether the last element of bools is Some(rid)
    if matches!(bools[bools_end - 1], Option::Some(_)) {
        // The last element of bools is Some(rid)
        // So we should have matched up to the second-to-last element
        assert(new_bools[bools_end - 1] == Option::Some(rid));
        assert(new_rids[rids_end - 1] == rid);
        assert(matches!(new_bools[bools_end - 1], Option::Some(_)));
        if let Option::Some(x) = new_bools[bools_end - 1] {
            assert(x == rid);
        }
        
        // Now check the recursive case
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
    } else {
        // The last element of bools is None
        // So the match should remain unchanged
        assert(new_bools[bools_end - 1] == Option::None);
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
    }

    // Check that the base case holds
    if bools_end == bools_start {
        assert(new_rids.len() == rids.len());
        assert(new_bools.len() == bools.len());
        assert(new_rids.len() == new_bools.len());
    }
}


}
