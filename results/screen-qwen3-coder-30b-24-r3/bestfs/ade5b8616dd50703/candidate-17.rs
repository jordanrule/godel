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
    let bools_end_new = bools_end;
    let rids_end_new = rids_end;

    if bools_end_new == bools_start {
        // Base case: empty sequence
        assert(bools_new == bools);
        assert(rids_match(bools_new, rids, bools_start, bools_end_new, rids_start, rids_end_new));
    } else {
        // Inductive case
        let bools_last = bools[bools_end - 1];
        if bools_last matches Option::Some(_) {
            // The last element is Some(id), so we must check that it matches
            // and then proceed recursively
            assert(bools_new[bools_end_new - 1] == Option::<ReqId>::None);
            assert(!(bools_new[bools_end_new - 1] matches Option::Some(_)));
            // By definition of rids_match, we know:
            // 1. rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            // 2. rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
            // So we can recurse on the prefix.
            assert(rids_match(bools_new, rids, bools_start, bools_end_new, rids_start, rids_end_new));
        } else {
            // The last element is None, so adding another None does not affect matching
            assert(bools_new[bools_end_new - 1] == Option::<ReqId>::None);
            assert(!(bools_new[bools_end_new - 1] matches Option::Some(_)));
            // We just need to ensure that the recursive call holds
            assert(rids_match(bools_new, rids, bools_start, bools_end_new, rids_start, rids_end_new));
        }
    }
}


}
