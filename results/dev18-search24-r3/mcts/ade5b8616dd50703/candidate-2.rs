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
        // Base case: both ranges are empty
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: bools_end > bools_start
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools.spec_index((bools_end - 1) as int);
        if last_bool.is_Some() {
            // The last element in bools is Some(id)
            // So we should match it against the last element in rids
            assert(rids[rids_end - 1] == last_bool.get_Some_0());
            
            // Now we remove that matching pair and recurse
            let new_bools = bools.take((last_idx as int)).push(Option::None);
            let new_rids = rids.take((rids_end - 1) as int);

            // We have to show that the recursive call holds
            rids_match_add_none(
                bools.take((last_idx as int)),
                rids.take((rids_end - 1) as int),
                bools_start,
                last_idx,
                rids_start,
                (rids_end - 1) as nat,
            );

            // By the induction hypothesis, we know:
            // rids_match(bools.take(last_idx), rids.take((rids_end - 1) as nat), bools_start, last_idx, rids_start, (rids_end - 1) as nat)

            // Now we want to show:
            // rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end)

            // So we unfold the definition again:
            reveal(rids_match);
            // Since bools_end > bools_start, we proceed to the inductive step
            // We already established the base case logic above

            // The key insight is that adding None at the end doesn't affect the matching behavior
            // of the prefix, since None doesn't require a corresponding element in rids.
            // Hence, the recursive call covers the correct subproblem.
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None, so we don't need to match anything from rids
            // The recursive call is:
            // rids_match(bools.take(last_idx), rids, bools_start, last_idx, rids_start, rids_end)
            // And we want to show:
            // rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end)
            // Which means that pushing None doesn't change the match behavior for the prefix.
            reveal(rids_match);
            // The recursive call applies correctly to the prefix
            // and the added None at the end doesn't interfere with matching
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
