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
        // Base case: empty range
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step
        let last_idx = (bools_end - 1) as nat;
        let bools_new = bools.push(Option::None);
        let bools_last = bools[last_idx];
        let bools_new_last = bools_new[last_idx];

        // The last element of the original sequence is unchanged
        assert(bools_new_last === bools_last);

        if bools_last.is_Some() {
            // The last element is Some(id), so we need to check that it's still matched
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids[rids_end - 1] == bools_new[last_idx].get_Some_0());

            // Now check the recursive call
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, (rids_end - 1) as nat);

            // The new sequence should match the old one up to the second-to-last element
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, (rids_end - 1) as nat));

            // Check that the last element matches correctly
            assert(rids[rids_end - 1] == bools_new[last_idx].get_Some_0());

            // Reconstruct the full result
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so it doesn't contribute to the matching
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
