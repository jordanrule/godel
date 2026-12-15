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
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        // This case should never happen because we're adding a new element that's Some(rid)
        // and the original sequence doesn't contain it at the end.
        // But we still need to handle the general logic correctly
        
        // We know from the precondition that rids_match holds
        // So, we have rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
        // After pushing, bools_new[bools_end] == Some(rid) and rids_new[rids_end] == rid
        // So we need to show the base case and recursive case hold
        
        assert(bools_new[bools_end].is_Some());
        assert(bools_new[bools_end].get_Some_0() == rid);
        assert(rids_new[rids_end] == rid);
        
        // By the definition of rids_match, we must also check:
        // rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end)
        // which means we need to verify:
        // 1. bools_new.len() == bools.len() + 1
        // 2. rids_new.len() == rids.len() + 1
        // 3. If bools_new[bools_end - 1] is Some, then rids_new[rids_end - 1] == bools_new[bools_end - 1]
        // 4. And recursively for the rest
        
        // Base case: when bools_end == bools_start, rids_end == rids_start
        if bools_end == bools_start {
            assert(rids_end == rids_start);
        } else {
            // Recursive step: we remove one element from both sequences
            // The new length of bools_new is bools.len() + 1
            // The new length of rids_new is rids.len() + 1
            // We already know the last element matches
            
            // Now we prove that the recursive part holds:
            // rids_match(bools_new, rids_new, bools_start, bools_end - 1, rids_start, rids_end - 1)
            
            // We can unfold rids_match for the recursive call
            reveal(rids_match);
            
            // We need to apply the lemma about filtering lengths
            // However, we don't directly use the lemma here.
            // Instead, we reason about the structure.
            
            // The key insight is that since we are pushing a new element to the end,
            // and the last element in the original bools was Some(rid), 
            // the condition checks if bools[bools_end - 1] is Some.
            // But since we just pushed a new element, the old bools_end - 1 index now corresponds
            // to the original bools_end - 2 index.
            
            // Let's reason carefully:
            // In the original rids_match, we had:
            // if bools[bools_end - 1].is_Some() {
            //     &&& rids_end > rids_start
            //     &&& rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            //     &&& rids_match(...)
            // }
            // After pushing, bools_new[bools_end] is Some(rid) and rids_new[rids_end] == rid
            // So the base case is true, and the recursive call needs to match up the remaining elements
            
            // We can unfold the recursive call:
            reveal(rids_match);
            
            // Now we can reason by cases:
            // Since bools_new[bools_end - 1] == bools[bools_end - 1] (the old element)
            // and bools[bools_end - 1].is_Some(), we proceed recursively
            // The result follows from the inductive hypothesis and the fact that the last elements match
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    } else {
        // bools[bools_end - 1] is None
        // So we don't increase rids_end
        // We just continue with the same recursive call
        reveal(rids_match);
        // The recursive case is unchanged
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
