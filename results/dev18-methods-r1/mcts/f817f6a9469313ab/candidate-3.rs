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
    
    // Case analysis based on whether the last element of bools is Some
    if bools[bools_end - 1].is_Some() {
        // The last element of bools was Some, so we must check that the last rid matches
        assert(new_rids.contains(rid) == true) by {
            reveal(rids_match);
            assert(new_rids.contains(rid) <==> (new_rids.len() > 0 && new_rids[new_rids.len() - 1] == rid)) by {
                lemma_seq_contains_after_push(new_rids.drop_last(), rid, rid);
            }
        }
        assert(new_bools.contains(Option::Some(rid)) == true) by {
            lemma_seq_contains_after_push(new_bools.drop_last(), Option::Some(rid), Option::Some(rid));
        }

        // Now check that rids_match holds for the updated sequences
        // By induction hypothesis, since we're adding a matching pair at the end,
        // the recursive call should preserve the property
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element of bools was None, so the rids sequence should remain unchanged
        assert(new_rids.contains(rid) == false) by {
            lemma_seq_contains_after_push(new_rids.drop_last(), rid, rid);
        }
        assert(new_bools.contains(Option::Some(rid)) == true) by {
            lemma_seq_contains_after_push(new_bools.drop_last(), Option::Some(rid), Option::Some(rid));
        }

        // Since the added element doesn't contribute to the match, we just need to ensure
        // that the prefix remains consistent
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
