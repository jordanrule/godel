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
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    // Otherwise, we have bools_end > bools_start
    let last_bool = bools[bools_end - 1];
    let last_rid = rids[rids_end - 1];

    // We know that bools[bools_end - 1] is Some(rid) in the new sequence
    // So, we can look at the recursive case based on the value of bools[bools_end - 1]
    if let Option::Some(_) = last_bool {
        // The last element was Some, so we need to check that the rid matches
        assert(last_bool.get_Some_0() == last_rid);
        assert(rids_new[rids_end - 1] == rid);
        assert(bools_new[bools_end - 1] == Option::Some(rid));

        // Now recursively call the lemma
        rids_match_add_rid(
            bools.drop_last(),
            rids.drop_last(),
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
            rid,
        );
        
        // After the recursive call, we know:
        // rids_match(bools.drop_last(), rids.drop_last(), bools_start, bools_end - 1, rids_start, rids_end - 1)
        // We also know from the recursive case that:
        // rids_match(bools_new.drop_last(), rids_new.drop_last(), bools_start, bools_end - 1, rids_start, rids_end - 1)
        // But since we're adding the same rid to both, and the recursive call already handles it correctly,
        // we just need to show that the added elements match up correctly.
        
        // We've added Option::Some(rid) to bools and rid to rids.
        // The base case should be handled already since bools_end > bools_start
        // And we've established the correspondence between the last elements
        
        // Prove the updated condition holds
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element was None, so it doesn't contribute to the rid count
        // Just recursively call the function without changing the rids_end
        rids_match_add_rid(
            bools.drop_last(),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
            rid,
        );

        // Since we didn't change rids_end, we can directly verify the result
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
