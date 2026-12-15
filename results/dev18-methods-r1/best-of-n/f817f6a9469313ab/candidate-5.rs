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

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    reveal(rids_match);
    if bools_end == bools_start {
        // Base case: empty sequence
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step: consider the last element
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        let last_rid = rids[rids_end - 1];

        if last_bool.is_Some() {
            // The last element in bools is Some(rid), so we must check if it matches the last rid
            assert(last_bool.get_Some_0() == last_rid);
            // Now we know the last elements match, so we proceed recursively
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            // Add the new element to both sequences and verify again
            assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
            assert(rids.push(rid).len() == rids.len() + 1);
            assert(bools.push(Option::Some(rid))[last_idx] == last_bool);
            assert(bools.push(Option::Some(rid))[bools_end] == Option::Some(rid));
            assert(rids.push(rid)[rids_end] == rid);
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None, so no change to the rid sequence
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
            assert(rids.push(rid).len() == rids.len() + 1);
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
