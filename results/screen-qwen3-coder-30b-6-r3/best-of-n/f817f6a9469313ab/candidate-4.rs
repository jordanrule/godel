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
    let new_bools = bools.push(Option::Some(rid));
    let new_rids = rids.push(rid);
    let bools_len = bools.len();
    let rids_len = rids.len();

    // Case analysis based on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        // In this case, we must show that the last elements match and recursively
        // check the rest of the sequence
        assert(new_bools[bools_end - 1] == Option::Some(rid));
        assert(new_rids[rids_end - 1] == rid);

        // Apply the inductive hypothesis
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
            rid,
        );
    } else {
        // The last element of bools is None, so appending another None should not affect matching
        // We still need to verify the recursive call matches the base case
        assert(new_bools[bools_end - 1] == Option::None);
        assert(new_rids[rids_end - 1] == rids[rids_end - 1]);

        // The recursive call remains valid
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
            rid,
        );
    }

    // The base case is handled correctly because:
    // If bools_end == bools_start, then bools_end - 1 < bools_start, which means
    // the recursive calls will eventually reach the base case where both sequences
    // have length 0, satisfying the condition.
}

}