use vstd::prelude::*;
use vstd::seq_lib;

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
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_new = bools.push(Option::None);
        let bools_new_last = bools_new[last_idx];
        let bools_last = bools[last_idx];

        // Case analysis based on whether the last element of bools is Some
        if bools_last.is_Some() {
            // The last element was Some(id), so we check that it matches the last id in rids
            assert(bools_new_last.is_Some());
            assert(bools_new_last.get_Some_0() == bools_last.get_Some_0());
            assert(rids[rids_end - 1] == bools_last.get_Some_0());

            // Recursively verify the prefix
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end - 1);
        } else {
            // The last element was None, so the match should be unchanged
            // We only need to ensure that adding None doesn't affect the matching logic
            assert(bools_new_last.is_None());
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
        }

        // Now apply the lemma to show that the lengths of filtered sequences are preserved
        let p = |x: Option<ReqId>| x.is_Some();
        lemma_filter_len_push(bools, p, Option::None);
        assert(bools_new.filter(p).len() == bools.filter(p).len() + 0);
        assert(bools_new.filter(p).len() == bools.filter(p).len());
    }
}

}