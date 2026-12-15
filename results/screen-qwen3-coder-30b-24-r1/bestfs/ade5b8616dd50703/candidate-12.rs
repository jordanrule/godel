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
        // Base case: empty range, so the result should also be empty
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Non-base case: analyze the last element of bools
        let last_bool = bools[bools_end - 1];
        let bools_new = bools.push(Option::None);
        let last_bool_new = bools_new[bools_end - 1];
        let last_bool_new2 = bools_new.spec_index((bools_end as int)); // This is the newly added None

        // Case analysis on whether the last element was Some
        if last_bool.is_Some() {
            // The last element is Some(id), so we expect id to be at rids[rids_end - 1]
            assert(last_bool.get_Some_0() == rids[rids_end - 1]);

            // The new sequence has one more element (None) at the end
            // So the length of filtered sequences must increase accordingly
            // We can now unfold the recursive call:
            let rids_new = rids;
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // The last element is None, so it doesn't contribute to matching
            assert(rids_match(
                bools_new,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            assert(rids_match(
                bools_new,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
