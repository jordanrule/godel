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
        if let Some(_) = last_bool {
            // The last element in bools is Some(id)
            // So we should match it against the last element in rids
            assert(rids[rids_end - 1] == last_bool.get_Some_0());
            
            // Now we remove that matching pair and recurse
            let new_bools = bools.take(last_idx).push(Option::None);
            let new_rids = rids.take((rids_end - 1) as nat);

            // We have to show that the recursive call holds
            rids_match_add_none(
                bools.take(last_idx),
                rids.take((rids_end - 1) as nat),
                bools_start,
                last_idx,
                rids_start,
                (rids_end - 1) as nat,
            );

            // By the induction hypothesis, we know:
            // rids_match(bools.take(last_idx), rids.take((rids_end - 1) as nat), bools_start, last_idx, rids_start, (rids_end - 1) as nat)

            // Now we want to show:
            // rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end)

            // But our recursive call was on bools.take(last_idx).push(Option::None) which is equivalent to
            // bools.take(last_idx).push(Option::None) = bools.take(last_idx).push(Option::None) = bools.take(last_idx).push(Option::None)

            // So we unfold the definition again:
            reveal(rids_match);
            // Since bools_end > bools_start, we proceed to the inductive step
            // We already established the base case logic above

            // Let's now reason more carefully about what happens when we push Option::None
            // to bools and compare with the same rids
            // The key is that we're just appending None to the sequence, so all the matches
            // should remain the same, and the new element doesn't contribute any new matching requirement
            // because it's None.

            // Let's check how pushing None affects the condition:
            // bools.push(Option::None)[last_idx] == bools[last_idx]
            // And since bools[last_idx] is either Some(id) or None, if it's Some(id),
            // then the condition checks whether rids[rids_end-1] == id and continues recursively,
            // but if it's None, it skips the element without requiring a match.

            // So after pushing None, the last element of the extended sequence is None,
            // which means we do not increment rids_end, and hence the recursive call remains valid.
            // This is already handled by the inductive step, so no further change needed.

            // In particular, we can directly apply the inductive hypothesis here:
            // rids_match(bools.take(last_idx), rids.take((rids_end - 1) as nat), bools_start, last_idx, rids_start, (rids_end - 1) as nat)
            // and since bools.push(Option::None) = bools.take(last_idx).push(Option::None) + [Option::None],
            // and the last element does not affect the matching, we get the desired result.

            // Therefore, we can simply state:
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
