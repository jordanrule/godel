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
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        // If it's Some, we must check that the last rid matches the new rid
        assert(new_rids.contains(rid) == true);
        assert(new_bools.contains(Option::Some(rid)) == true);
        
        // Use lemma to ensure the lengths match
        lemma_filter_len_push(new_bools, |x| x.is_Some(), Option::Some(rid));
        lemma_filter_len_push(new_rids, |x| x != 0, rid);

        // The recursive case should still hold
        assert(rids_match(
            bools,
            rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
        ));
        
        // Now we can unfold the definition of rids_match for the new sequence
        reveal(rids_match);
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        // If it's None, the logic is simpler
        assert(new_bools.contains(Option::Some(rid)) == true);
        assert(new_rids.contains(rid) == true);
        lemma_filter_len_push(new_bools, |x| x.is_Some(), Option::Some(rid));
        lemma_filter_len_push(new_rids, |x| x != 0, rid);
        
        // Recursively apply the hypothesis
        reveal(rids_match);
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    }
}


}
