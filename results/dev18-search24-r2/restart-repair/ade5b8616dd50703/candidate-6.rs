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
    
    // Case analysis on whether the last element of bools is Some(_) or None
    if bools[bools_end - 1].is_Some() {
        // The last element is Some(id), so we need to check that the property still holds
        // after appending None
        
        // By the definition of rids_match, since bools[bools_end - 1] is Some(id),
        // we have:
        // 1. rids_end > rids_start
        // 2. rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
        // 3. rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)

        // Now consider rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end)
        // Since bools_new[bools_end - 1] == bools[bools_end - 1], it is also Some(id)
        // Therefore, the same conditions should hold:
        // - rids_end > rids_start (still true)
        // - rids[rids_end - 1] == bools_new[bools_end - 1].get_Some_0() (still true)
        // - rids_match(bools_new, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)

        // To show that rids_match(bools_new, rids, bools_start, bools_end - 1, rids_start, rids_end - 1) 
        // holds, we can appeal to the precondition, because bools_new[0..bools_end - 1] == bools[0..bools_end - 1]
        // and rids[0..rids_end - 1] == rids[0..rids_end - 1]
        assert(bools_new.take((bools_end - 1) as int) == bools.take((bools_end - 1) as int));
        assert(bools_new.drop_last() == bools);
        assert(rids_match(bools_new, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
        
        // The case where the last element is Some(id) does not change with the addition of None
        // So the result follows directly from the recursive case in rids_match
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element is None, so the last element doesn't contribute to matching
        // Thus, we must verify that rids_match still holds for the shorter sequence
        // We know that rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end) holds
        // because bools[bools_end - 1] is None, so the last element contributes nothing to matching.
        // When we append None to bools, the last element of bools_new is None too,
        // hence the same logic applies to bools_new.
        assert(rids_match(bools_new, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    }
}

}