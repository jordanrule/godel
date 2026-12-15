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
    if bools_end == bools_start {
        // Base case: empty sequence, so the property holds trivially.
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_last = bools[last_idx];
        if matches!(bools_last, Option::Some(_)) {
            // Case 1: The last element of bools is Some(id).
            // We must show that rids_match holds after pushing None.
            // By the definition of rids_match, we know:
            // 1. rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            // 2. rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1)
            //
            // After pushing None, we have:
            // bools.push(None) = bools + [None]
            // So we need to check if rids_match(bools + [None], rids, bools_start, bools_end, rids_start, rids_end)
            // This should still hold because the last element is None, so we recurse without changing rids_end.
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case 2: The last element of bools is None.
            // Then the last element of bools.push(Option::None) is also None.
            // Therefore, we can simply recurse with the same rids_end, which means
            // the recursive call is rids_match(bools.push(None), rids, bools_start, last_idx, rids_start, rids_end)
            // But since we're pushing None, the bools_end stays the same.
            // The recursive call in the original rids_match will be over bools[bools_start..last_idx],
            // and we still want to match it against rids[rids_start..rids_end].
            // So we just proceed with the recursive call.
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
        }
    }
}


}
