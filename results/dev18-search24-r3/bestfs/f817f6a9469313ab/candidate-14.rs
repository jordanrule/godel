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
    
    // Case analysis on the last element of bools
    if matches!(bools[bools_end - 1], Option::Some(_)) {
        // The last element is Some(_), so we must have matched it already
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
        let last_rid = if let Option::Some(x) = bools[bools_end - 1] { x };
        assert(rids[rids_end - 1] == last_rid);
        assert(rids_new[rids_end] == rid);
        assert(bools_new[bools_end] == Option::Some(rid));
        
        // Now prove that the prefix still matches correctly
        rids_match_add_rid(
            bools.drop_last(),
            rids.drop_last(),
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
            rid,
        );
        
        // The recursive call ensures the prefix matches
        // We now show that the full sequence also matches
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element is None, so adding another None should not affect matching
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
        assert(bools_new[bools_end] == Option::Some(rid));
        assert(rids_new[rids_end] == rid);
        
        // The recursive call handles the prefix correctly
        rids_match_add_rid(
            bools.drop_last(),
            rids.drop_last(),
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
            rid,
        );
        
        // The base case and inductive step ensure correctness
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
