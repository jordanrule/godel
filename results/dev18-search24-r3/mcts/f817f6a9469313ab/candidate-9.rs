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
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let last_bool = bools[bools_end - 1];
        if matches!(last_bool, Option::Some(_)) {
            // The last element is Some(id), so we must check that id matches
            let id = last_bool.get_Some_0();
            assert(rids[rids_end - 1] == id);
            
            // Now check the recursive case after removing the last elements
            let bools_new = bools.push(Option::Some(rid));
            let rids_new = rids.push(rid);
            let bools_tail = bools.skip(0).drop_last();
            let rids_tail = rids.skip(0).drop_last();

            // Check if the recursive call holds
            rids_match_add_rid(
                bools_tail,
                rids_tail,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
                rid,
            );

            // Reveal the definition of rids_match again
            reveal(rids_match);

            // Verify the resulting condition
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // Last element is None, so it doesn't contribute to the matching
            // Recursively verify with the same rids_end
            rids_match_add_rid(
                bools.skip(0).drop_last(),
                rids.skip(0).drop_last(),
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end,
                rid,
            );

            reveal(rids_match);
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
