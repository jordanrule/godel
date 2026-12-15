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
    assert(new_bools.len() == bools.len() + 1);
    assert(new_rids.len() == rids.len() + 1);

    // Case analysis on whether the last element of bools was Some(rid)
    if matches!(bools[bools_end - 1], Option::Some(_)) {
        // The last element of bools was Some(rid), so we must have that
        // rids[rids_end - 1] == bools[bools_end - 1].get_Some_0().
        // We also know that rids_match holds for the old sequences.
        // After pushing rid, we should still have a match.
        assert(new_rids[rids_end] == rid);
        assert(new_bools[bools_end] == Option::Some(rid));
        assert(new_rids[rids_end] == new_bools[bools_end].get_Some_0());
        // Now we can recursively apply the lemma to the prefix.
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
        // The last element of bools was None, so the match is unchanged.
        // We just need to verify that the property still holds after appending.
        // Since the last element of bools is None, it doesn't contribute to matching,
        // so the rids_match property remains valid.
        assert(new_bools[bools_end] == Option::Some(rid));
        assert(!matches!(new_bools[bools_end], Option::Some(_)) == false); // This is always true
        // So we don't need to change anything in the rids part
        // Just recurse on the shorter sequence.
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

    // Now handle the base case
    if bools_end == bools_start {
        assert(new_rids.len() == rids.len() + 1);
        assert(new_bools.len() == bools.len() + 1);
        assert(new_rids[rids_end] == rid);
        assert(new_bools[bools_end] == Option::Some(rid));
    }
}


}
