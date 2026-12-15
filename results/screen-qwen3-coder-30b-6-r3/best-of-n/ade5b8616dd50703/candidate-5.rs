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
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools_new == bools);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step
        let last_idx = (bools_end - 1) as nat;
        let bools_tail = bools.take(last_idx);
        let bools_new_tail = bools_new.take(last_idx);
        assert(bools_new_tail =~= bools_tail) by {
            reveal(Seq::take);
            assert(bools_new_tail.len() == bools_tail.len());
            assert forall|i| 0 <= i < bools_tail.len() implies bools_new_tail[i] == bools_tail[i] by {
                assert(bools_new_tail[i] == bools_tail[i]);
            }
        }
        if bools[last_idx].is_Some() {
            // The last element was Some(_), so we must match the last rid
            assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end) == true);
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(bools_new[last_idx] == bools[last_idx]);
            assert(bools_new[last_idx].is_Some());
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end) == true) by {
                reveal(rids_match);
                assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end - 1));
                assert(rids[rids_end - 1] == bools_new[last_idx].get_Some_0());
                assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end - 1) == true);
                assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
            }
        } else {
            // The last element was None, so we do not advance the rids index
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end) == true) by {
                reveal(rids_match);
                assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
                assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
            }
        }
    }
}


}
