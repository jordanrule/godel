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
        // Base case: empty sequences
        assert(rids_end == rids_start);
        assert(rids_new == rids.push(rid));
        assert(bools_new == bools.push(Option::Some(rid)));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        
        if last_bool.is_Some() {
            // The last element in bools is Some(rid)
            assert(last_rid == last_bool.get_Some_0());
            
            // By the precondition, rids_match holds for the prefix
            // Now we show it still holds after appending rid to both
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            
            // Show that the suffix matches too
            assert(rids_new == rids.push(rid));
            assert(bools_new == bools.push(Option::Some(rid)));
            
            // Since we're adding to the end, we must check that the last element
            // of the new sequences corresponds correctly
            
            // We know that bools_new[bools_end] == Some(rid)
            // And rids_new[rids_end] == rid
            assert(bools_new[bools_end] === Option::Some(rid));
            assert(rids_new[rids_end] === rid);
            
            // The recursive call should match
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // The last element in bools is None, so no rid was matched
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
            
            // Now check that adding the new elements doesn't break anything
            assert(rids_new == rids.push(rid));
            assert(bools_new == bools.push(Option::Some(rid)));
            
            // Check that the new sequence still maintains the property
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
