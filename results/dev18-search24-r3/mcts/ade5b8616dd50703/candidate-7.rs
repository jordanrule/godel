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
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(rids.len() == rids.len());
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        let last_rid = if matches!(last_bool, Some(_)) {
            last_bool.get_Some_0()
        } else {
            arbitrary()
        };
        let bools_new = bools.push(Option::None);
        let bools_new_last_idx = (bools_new.len() - 1) as nat;
        let last_bool_new = bools_new[bools_new_last_idx];

        if matches!(last_bool, Some(_)) {
            assert(last_bool_new == Option::None);
            assert(!matches!(last_bool_new, Some(_)));
            // The last element of bools is Some(_), so it should match the last rid in rids
            // After pushing None, we have one more element in bools but no corresponding rid
            // So the matching should proceed without changing the rids part
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element of bools is None, so it doesn't contribute to rids
            // After pushing None, the behavior should remain the same
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
