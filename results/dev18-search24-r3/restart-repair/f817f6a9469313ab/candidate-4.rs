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
        // Inductive case: non-empty range
        let bools_tail = bools.take((bools_end - 1) as int);
        let rids_tail = rids.take((rids_end - 1) as int);
        
        // Analyze the last element of bools
        let last_bool = bools[bools_end - 1];
        if let Option::Some(rid_last) = last_bool {
            // The last element was Some(rid')
            
            // By the precondition, we know that rids_match holds
            // This means the last rid in rids matches the last Some value in bools
            assert(rids[rids_end - 1] == rid_last);
            
            // Now we add a new Some(rid) at the end
            // We need to show that the new rids_match still holds
            // The new sequence should match up to the new end
            
            // Since we're adding a new element to both sequences,
            // and it's a Some(rid), the last element of rids_new
            // must be rid, and the last element of bools_new must be Some(rid)
            
            // Let's check if the recursive case applies
            assert(rids_new == rids_tail.push(rid_last).push(rid));
            assert(bools_new == bools_tail.push(last_bool).push(Option::Some(rid)));
            
            // The recursive call is valid since bools_end - 1 < bools_end
            rids_match_add_rid(
                bools_tail,
                rids_tail,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
            
            // Now, we need to ensure that the final result matches
            // The base case handles the empty sequence, so we proceed recursively
            // The key is that the last element of bools_new is Some(rid)
            // and the last element of rids_new is rid
            assert(rids_new[(rids_end - 1) as int] == rid_last);
            assert(rids_new[rids_end as int] == rid);
            assert(bools_new[(bools_end - 1) as int] == last_bool);
            assert(bools_new[bools_end as int] == Option::Some(rid));
            
            // The recursive call ensures that the prefix matches correctly
            // and the new elements match correctly
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element was None
            // So, the recursive call should hold without changing rids
            assert(bools_new == bools_tail.push(Option::None).push(Option::Some(rid)));
            assert(rids_new == rids);
            
            // The recursive call is valid since we're not changing the rids part
            rids_match_add_rid(
                bools_tail,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
            
            // The base case handles empty sequences
            // For non-empty sequences where the last element is None,
            // the property still holds because we're just adding another None
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
