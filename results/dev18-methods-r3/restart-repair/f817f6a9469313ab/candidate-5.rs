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
        assert(rids_end == rids_start);
        assert(bools_new == bools.push(Option::Some(rid)));
        assert(rids_new == rids.push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: non-empty range
        let last_idx = (bools_end - 1) as nat;
        let bools_last = bools[last_idx];
        
        if bools_last.is_Some() {
            // The last element is Some(rid')
            let rid_last = bools_last.get_Some_0();
            
            // By precondition, we have rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
            // which means rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            // So rids[rids_end - 1] == rid_last
            
            // Now we want to show that rids_match(bools.push(Some(rid)), rids.push(rid), ...)
            // We need to check the last elements match.
            // The last element in bools_new is Some(rid)
            // The last element in rids_new is rid
            // So we need to show that rid == rid_last from the premise
            
            // Since bools[bools_end - 1] == Some(rid_last), and bools_new[bools_new.len() - 1] == Some(rid),
            // we want to ensure that the prefix matches properly.
            
            // The key insight is that the recursive call will match the prefix correctly
            // because we're adding to the end.
            
            // The recursive call in the spec should still hold
            assert(rids[rids_end - 1] == rid_last);
            assert(rids_new[rids_new.len() - 1] == rid);
            assert(rids_new[rids_new.len() - 1] == rids[rids_end - 1]);
            
            // Now use the inductive hypothesis
            rids_match_add_rid(
                bools.drop_last(),
                rids.drop_last(),
                bools_start,
                last_idx,
                rids_start,
                rids_end - 1,
                rid,
            );
            
            // This implies that the prefix up to the last element satisfies the property
            // So we can unfold the definition of rids_match again
            reveal(rids_match);
            // After unfolding, we get the correct result
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so no additional rid to match
            // The recursive call doesn't consume any rid from rids
            rids_match_add_rid(
                bools.drop_last(),
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
                rid,
            );
            
            reveal(rids_match);
            // The base case should handle this
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
