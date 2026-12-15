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
        assert(bools_new == bools.push(Option::Some(rid)));
        assert(rids_new == rids.push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if last_bool.is_Some() {
            // The last element in bools is Some(rid')
            let rid_last = last_bool.get_Some_0();
            // By precondition, we know that rids[rids_end - 1] == rid_last
            assert(rids[rids_end - 1] == rid_last);
            
            // Now, we want to show that the new sequence also matches
            // The last element in bools_new is Some(rid), which should match the last in rids_new
            assert(rids_new[rids_end as int] == rid); // This is from the push operation
            
            // We can now recursively invoke the lemma for the prefix
            rids_match_add_rid(
                bools.take(last_idx),
                rids.take((rids_end - 1) as nat),
                bools_start,
                last_idx,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
            
            // After the recursive call, we have:
            // rids_match(bools.take(last_idx), rids.take(rids_end - 1), bools_start, last_idx, rids_start, rids_end - 1)
            // We need to show that this implies the desired result for the full sequences.
            
            // Let's unfold the definition of rids_match for the new sequences
            // The recursive call shows:
            // rids_match(bools.take(last_idx), rids.take(rids_end - 1), bools_start, last_idx, rids_start, rids_end - 1)
            // So we just need to verify that the new last elements also match:
            assert(rids_new[(rids_end - 1) as int] == bools_new[last_idx].get_Some_0());
            assert(rids_new[rids_end as int] == rid);
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            // We don't change anything in rids, so the matching continues unchanged
            rids_match_add_rid(
                bools.take(last_idx),
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
                rid,
            );
            // Since the last element was None, and we're appending a new None, the property still holds
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}