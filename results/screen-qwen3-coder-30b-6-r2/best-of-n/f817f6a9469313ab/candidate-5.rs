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
    
    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(bools_new.len() == bools.len() + 1);
        assert(rids_new.len() == rids.len() + 1);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case
        let bools_end_prev = (bools_end - 1) as nat;
        let rids_end_prev = (rids_end - 1) as nat;
        
        // We need to show that the recursive structure is preserved
        if bools[bools_end - 1].is_Some() {
            assert(bools_new[bools_end - 1] == Option::Some(rid));
            assert(bools_new[bools_end - 1].is_Some());
            assert(rids_new[rids_end - 1] == rid);
            assert(rids_new[rids_end - 1] == bools_new[bools_end - 1].get_Some_0());
            
            // By the inductive hypothesis
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end_prev,
                rid,
            );
            
            // Now we need to show that the result holds for the extended sequences
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None, so the matching should proceed without changing rids_end
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end,
                rid,
            );
            
            // The last element in bools is None, so rids_end does not change
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
