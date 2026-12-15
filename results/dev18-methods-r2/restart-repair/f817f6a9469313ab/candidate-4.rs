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
    
    // Case analysis on whether bools_end == bools_start
    if bools_end == bools_start {
        assert(bools_new.len() == bools.len() + 1);
        assert(rids_new.len() == rids.len() + 1);
        assert(rids_new == rids.push(rid));
        assert(bools_new == bools.push(Option::Some(rid)));
        assert(rids_end == rids_start);
        assert(rids_new.len() == rids.len() + 1);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        
        // We want to show that rids_match holds after adding the element
        // Let's consider two cases based on whether the last element is Some
        
        // Case 1: last_bool.is_Some() is true
        if last_bool.is_Some() {
            assert(last_bool.get_Some_0() == last_rid);
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_new[rids_end - 1] == rid);
            assert(rids_new[rids_end - 1] == last_rid || rids_new[rids_end - 1] == rid);
            
            // Now we check what happens when we add the new element to both sequences
            // The last element of bools_new is Some(rid)
            // The last element of rids_new is rid
            
            // So the condition should hold for the recursive call
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // Case 2: last_bool.is_Some() is false
            // Then the recursive call just continues without updating rids_end
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
