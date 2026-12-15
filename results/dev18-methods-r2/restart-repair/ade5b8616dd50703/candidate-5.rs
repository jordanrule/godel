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
        // Base case: empty sequence
        assert(bools.push(Option::None) == bools);
        assert(rids_end == rids_start);
    } else {
        // Non-empty case: split into last element and rest
        let last_idx = (bools_end - 1) as nat;
        let bools_new = bools.push(Option::None);

        // Case split on whether the last element in bools is Some or None
        match bools[last_idx] {
            Some(id) => {
                // The last element in bools was Some(id)
                // Then the last element in bools_new is also Some(id)
                // and we must verify that the recursive call still holds
                assert(bools_new[last_idx] === bools[last_idx]);
                assert(bools_new[last_idx].is_Some());
                assert(bools_new[last_idx].get_Some_0() === id);
                assert(rids[rids_end - 1] === id);
                assert(rids_match(bools_new.drop_last(), rids, bools_start, last_idx, rids_start, rids_end - 1));
                assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
            },
            None => {
                // The last element in bools was None
                // So bools_new has the same structure up to the last element
                assert(bools_new[last_idx] === bools[last_idx]);
                assert(!bools_new[last_idx].is_Some());
                assert(rids_match(bools_new.drop_last(), rids, bools_start, last_idx, rids_start, rids_end));
                assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
            }
        }
    }
}


}
