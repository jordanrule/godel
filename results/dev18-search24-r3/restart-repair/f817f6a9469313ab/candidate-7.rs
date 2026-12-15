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
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_bool = bools[bools_end - 1];
        if last_bool.is_Some() {
            // The last element in bools is Some(rid')
            let rid_prime = last_bool.get_Some_0();
            // By the precondition, we know that rids_match holds for the prefix
            // We now need to show that it also holds after adding a new Some(rid) at the end
            // The new sequence has one more element than the old ones, so we're comparing:
            // bools.push(Some(rid)) vs rids.push(rid)
            // The last elements must match by construction.
            // We can unfold the definition of rids_match to see what happens.
            // Since bools[bools_end - 1] is Some(rid_prime), we have:
            // - rids[rids_end - 1] == rid_prime
            // - rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
            // After pushing, we get:
            // - bools.push(Some(rid))[bools_end] == Some(rid)
            // - rids.push(rid)[rids_end] == rid
            // So we must check if rids_match holds for the new sequences.
            // Since bools[bools_end - 1] was Some(rid_prime), and we're adding Some(rid),
            // the result should still match.
            reveal(rids_match);
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            // We're essentially adding another None to both sequences.
            // This means the rids_match relation should still hold for the same ranges.
            reveal(rids_match);
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        }
    }
}

} // verus!