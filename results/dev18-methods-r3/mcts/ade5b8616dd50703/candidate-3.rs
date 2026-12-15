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
    assert(bools_end == bools_start || 
        (bools[bools_end - 1].is_Some() ==> 
            (rids_end > rids_start && 
             rids[rids_end - 1] == bools[bools_end - 1].get_Some_0() &&
             rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat)))
        ||
        (!bools[bools_end - 1].is_Some() ==> 
            rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end)));

    // We want to prove that the result of rids_match remains true after pushing None.
    // The key insight is that adding None to the end of bools doesn't change any of the
    // existing elements' properties relevant to rids_match, so we can reason about
    // whether the last element of bools is Some or None, and handle each case accordingly.

    // First, let's consider what happens when bools[bools_end - 1] is Some.
    // In that case, we know rids[rids_end - 1] == bools[bools_end - 1].get_Some_0().
    // After pushing None, the last element is None, which means the condition for
    // the recursive call changes, but since the last element is now None, it should
    // not affect the matching of rids.

    // Case analysis:
    if bools_end == bools_start {
        // Base case: empty range, trivially holds.
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Non-trivial case: bools_end > bools_start
        let last_idx = (bools_end - 1) as nat;
        if bools[last_idx].is_Some() {
            // If the last element in bools is Some, then rids_match recursively
            // checks that the last rids element matches the last bools element.
            // Adding None at the end does not change the matching logic for earlier elements.
            // So we can unfold the definition of rids_match and check the conditions hold.
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            // Now, in the updated bools with None appended, we have:
            // - bools.push(Option::None)[last_idx] == bools[last_idx]
            // - bools.push(Option::None)[bools_end - 1] == Option::None
            // Since bools.push(Option::None)[bools_end - 1] is None, we do not
            // require a corresponding rids element to match, hence the recursive
            // call does not involve reducing rids_end.
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // If the last element is None, then the recursive call in rids_match
            // does not reduce rids_end, which also applies here.
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
