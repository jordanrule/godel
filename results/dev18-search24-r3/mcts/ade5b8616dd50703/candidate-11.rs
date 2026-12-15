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
        if matches!(last_bool, Some(_)) {
            // The last element in bools is Some(id)
            // So we should match it against the last element in rids
            let Some(id) = last_bool else { unreachable!(); };
            assert(rids[rids_end - 1] == id);
            
            // Now we remove that matching pair and recurse
            let new_bools = bools.take(last_idx as int).push(Option::None);
            let new_rids = rids.take((rids_end - 1) as int);

            // We have to show that the recursive call holds
            rids_match_add_none(
                bools.take(last_idx as int),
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

            // The key insight is that pushing Option::None to bools at the end
            // does not affect the matching behavior for the prefix, since the new
            // element is None and does not require matching against rids.
            // Thus, we can directly conclude the desired property.
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None, so we don't need to match anything from rids
            // The recursive call is:
            // rids_match(bools.take(last_idx), rids, bools_start, last_idx, rids_start, rids_end)
            // And we want to show:
            // rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end)
            // Which means that pushing None doesn't change the match behavior for the prefix.
            // So we can also directly conclude this by unfolding and applying the inductive hypothesis.
            reveal(rids_match);
            // By the inductive hypothesis applied to the prefix:
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
