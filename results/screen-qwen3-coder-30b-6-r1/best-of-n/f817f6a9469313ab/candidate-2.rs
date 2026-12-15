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
        // Base case: empty range
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if last_bool.is_Some() {
            // The last element in bools is Some(rid')
            let rid_prime = last_bool.get_Some_0();
            // By precondition, we know that rids[rids_end - 1] == rid_prime
            assert(rids[last_idx] == rid_prime);
            // Now, let's unfold the recursive call in the postcondition
            // We must show that rids_match(bools_new, rids_new, ...) holds
            
            // First, check the base case condition
            assert(rids_new[last_idx] == rid_prime);
            
            // Check that the recursive call matches the expected form
            // The recursive call is:
            // rids_match(bools, rids, bools_start, last_idx, rids_start, last_idx)
            // Which should be true by our inductive hypothesis since we added (Some(rid)) to the end
            // and also pushed rid to rids
            
            // Since bools_new[last_idx] == last_bool (which is Some(rid_prime))
            // and rids_new[last_idx] == rid_prime, we can proceed to the recursive call
            
            // Apply the inductive hypothesis
            rids_match_add_rid(bools, rids, bools_start, last_idx, rids_start, last_idx, rid_prime);
            
            // Now we must verify the postcondition for the full sequence
            // The new bools has the same elements except the last one is Some(rid)
            // The new rids has the same elements except the last one is rid
            // So it suffices to show that the final elements match
            assert(bools_new[last_idx] == last_bool);
            assert(rids_new[last_idx] == rid_prime);
            assert(bools_new[bools_end - 1] == Option::Some(rid));
            assert(rids_new[rids_end - 1] == rid);
        } else {
            // The last element in bools is None
            // In this case, the recursive call is unchanged
            rids_match_add_rid(bools, rids, bools_start, last_idx, rids_start, rids_end, rid);
        }
    }
}


}
