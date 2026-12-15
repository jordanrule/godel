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

pub proof fn rids_match_add_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
{
    reveal(rids_match);
    let bools_new = bools.push(Option::None);
    assert(bools_new.len() == bools.len() + 1);
    
    // We need to show that rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end) holds.
    // This means we must check the base case and recursive cases for the definition of rids_match.

    if bools_end == bools_start {
        // Base case: both ranges are empty.
        assert(bools_new[bools_end as int - 1].is_None());
        assert(rids_end == rids_start);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case: bools_end > bools_start.
        let last_idx = (bools_end - 1) as nat;
        
        // The element at the end of the sequence.
        let last_bool = bools.spec_index(last_idx as int);
        let last_bool_new = bools_new.spec_index(last_idx as int);
        
        // Check whether last_bool is Some or None.
        if last_bool.is_Some() {
            // Case 1: last_bool is Some(v) => we have a matching entry in rids.
            assert(last_bool_new.is_Some()); // because we just pushed None, so it didn't change.
            assert(last_bool_new.get_Some_0() == last_bool.get_Some_0());
            assert(rids[rids_end as int - 1] == last_bool.get_Some_0());
            
            // Now we recursively verify the prefix.
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case 2: last_bool is None => no matching entry in rids.
            assert(last_bool_new.is_None());
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}