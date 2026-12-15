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
        // Base case: empty range, so bools_end == bools_start == rids_end == rids_start
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_last = bools[last_idx];
        if bools_last.is_Some() {
            // The last element in bools is Some(id)
            // So we know that rids ends with id, and the rest matches
            assert(bools_last.get_Some_0() == bools[last_idx]);
            assert(bools.push(Option::None)[last_idx] == bools[last_idx]);
            assert(bools.push(Option::None)[bools_end - 1] == bools_last);
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            // Now we must show that the recursive call holds for the extended sequence
            // We already know the prefix up to last_idx matches
            // and the last element of rids is the same as bools' last element
            // so the result should still match after adding None
            assert(bools.push(Option::None).contains(bools_last.get_Some_0()));
            assert(rids.contains(bools_last.get_Some_0()));
            // Pushing None doesn't affect the last element of rids
            // So the recursive call remains valid
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end - 1);
        } else {
            // The last element in bools is None, so no change in rids
            // Just continue recursively without modifying rids_end
            assert(bools.push(Option::None)[last_idx] == bools[last_idx]);
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
        }
    }
}


}
