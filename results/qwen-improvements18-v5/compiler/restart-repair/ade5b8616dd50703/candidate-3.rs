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
    let bools_pushed = bools.push(Option::None);
    if bools_end == bools_start {
        // Base case: both ranges are empty, so the result is trivially true
        assert(bools_pushed == bools);
        assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: we analyze the last element of bools
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if let Some(_) = last_bool {
            // The last element is Some(id), so we need to verify that the new sequence
            // still matches the rids in the same way
            assert(bools_pushed[last_idx] == last_bool);
            assert(bools_pushed[last_idx].is_Some());
            assert(bools_pushed[last_idx].get_Some_0() == last_bool.get_Some_0());
            assert(bools_pushed == bools.push(Option::None));
            assert(bools_pushed.take(bools_end) == bools.take(bools_end));
            assert(bools_pushed.drop_last() == bools);
            assert(rids_match(bools_pushed.drop_last(), rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so we just extend the sequence with None
            assert(bools_pushed[last_idx] == last_bool);
            assert(bools_pushed == bools.push(Option::None));
            assert(rids_match(bools_pushed.drop_last(), rids, bools_start, bools_end - 1, rids_start, rids_end));
            assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
