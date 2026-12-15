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

    // Case analysis on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        assert(new_bools[bools_end - 1] == bools[bools_end - 1]);
        assert(new_rids[rids_end - 1] == rids[rids_end - 1]);
        assert(new_bools[bools_end - 1] == Option::Some(rids[rids_end - 1]));
        assert(new_rids[rids_end - 1] == rids[rids_end - 1]);
        assert(new_bools[bools_end - 1].is_Some());
        assert(new_rids[rids_end - 1] == new_bools[bools_end - 1].get_Some_0());

        // Inductive step
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
            rid,
        );
    } else {
        // The last element is None, so we don't add anything to rids
        // The recursive call remains unchanged
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end,
            rid,
        );
    }

    // Now handle the added element at the end
    let new_bools_last = new_bools[bools_end];
    let new_rids_last = new_rids[rids_end];

    // We know that new_bools[bools_end] = Some(rid)
    assert(new_bools_last.is_Some());
    assert(new_bools_last.get_Some_0() == rid);
    assert(new_rids_last == rid);

    // Since we're pushing to both sequences, we can now conclude the result
    reveal(rids_match);
}


}
