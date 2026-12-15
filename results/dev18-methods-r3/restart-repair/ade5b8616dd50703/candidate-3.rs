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
    let new_bools = bools.push(Option::None);
    let last_idx = (bools_end - 1) as nat;
    
    // Case analysis on whether the last element of bools is Some or None
    if bools[last_idx].is_Some() {
        // The last element of bools is Some(v), so we must have rids[rids_end - 1] == v
        // and the prefix should match recursively
        assert(new_bools[last_idx].is_Some()) by {
            reveal(Seq::push);
            assert(new_bools[last_idx] == bools[last_idx]) by {
                reveal(Seq::push);
            }
        }

        // The new sequence has the same elements except for a None appended at the end,
        // so the matching condition should hold for the prefix
        assert(rids[rids_end - 1] == new_bools[last_idx].get_Some_0()) by {
            reveal(Seq::push);
            assert(new_bools[last_idx] == bools[last_idx]) by {
                reveal(Seq::push);
            }
        }

        // Recursively show that the prefix matches
        rids_match_add_none(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1);

        // Now show that the overall structure still matches
        reveal(Seq::push);
        reveal(Seq::push);
        assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element of bools is None, so adding another None doesn't affect the matching
        reveal(Seq::push);
        assert(new_bools[last_idx] == bools[last_idx]) by {
            reveal(Seq::push);
        }
        assert(!new_bools[last_idx].is_Some()) by {
            reveal(Seq::push);
            assert(new_bools[last_idx] == bools[last_idx]) by {
                reveal(Seq::push);
            }
        }

        // Recursively check prefix without changes to rids_end
        rids_match_add_none(bools, rids, bools_start, bools_end - 1, rids_start, rids_end);

        // Since the last element was None, the extended sequence also ends with None
        reveal(Seq::push);
        assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
