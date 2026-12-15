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
        // Base case: both ranges are empty
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        let last_rid = rids[rids_end - 1];

        // Case analysis on whether the last element of bools is Some
        if last_bool.is_Some() {
            // The last element in bools is Some(rid)
            assert(last_bool.get_Some_0() == last_rid);

            // Now we must verify that the recursive call holds after pushing rid
            let new_bools = bools.push(Option::Some(rid));
            let new_rids = rids.push(rid);
            let new_bools_end = bools_end;
            let new_rids_end = rids_end;

            // Apply the lemma for the recursive step
            assert(new_bools.take(new_bools_end) =~= bools.take(last_idx).push(Option::Some(rid)));
            assert(new_rids.take(new_rids_end) =~= rids.take(rids_end).push(rid));

            // Use the fact that the prefix matches
            rids_match_add_rid(
                bools.take(last_idx),
                rids.take(rids_end),
                bools_start,
                last_idx,
                rids_start,
                rids_end - 1,
                rid,
            );

            // Ensure the new elements match correctly
            assert(new_rids[new_rids_end - 1] == new_bools[new_bools_end - 1].get_Some_0());

            // Final check: the whole structure matches
            assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            // We don't add anything to rids, so it should still match
            rids_match_add_rid(
                bools.take(last_idx),
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
                rid,
            );
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
