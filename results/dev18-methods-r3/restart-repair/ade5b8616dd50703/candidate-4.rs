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
    let new_bools = bools.push(Option::None);
    let last_idx = (bools_end - 1) as nat;
    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools == bools);
        assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: non-empty range
        if bools[last_idx].is_Some() {
            // The last element in bools is Some(id)
            // So we must have rids[rids_end - 1] == id and match continues
            assert(new_bools[last_idx] === bools[last_idx]);
            assert(new_bools[last_idx].is_Some());
            assert(new_bools[last_idx].get_Some_0() == bools[last_idx].get_Some_0());
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids[rids_end - 1] == new_bools[last_idx].get_Some_0());

            // Now check that the recursive call matches
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(new_bools, rids, bools_start, last_idx, rids_start, rids_end - 1));

            // Since we're adding None at the end, the subsequence up to last_idx should still match
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            // So it doesn't contribute to matching, but we're adding another None
            assert(!bools[last_idx].is_Some());
            assert(!new_bools[last_idx].is_Some());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(new_bools, rids, bools_start, last_idx, rids_start, rids_end));
            // Recursive call preserves the property because we just added a None
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
