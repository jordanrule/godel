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
    let bools_ext = bools.push(Option::Some(rid));
    let rids_ext = rids.push(rid);
    
    assert(bools_ext.len() == bools.len() + 1);
    assert(rids_ext.len() == rids.len() + 1);
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools[bools_end - 1].is_Some() {
        // The last element of bools was Some(rid'), so we must have rid' == rid
        // and the recursive call should still hold.
        let rid_prime = choose|rid_p: ReqId| bools[bools_end - 1] == Option::Some(rid_p);
        assert(bools[bools_end - 1] == Option::Some(rid_prime));
        assert(rids[rids_end - 1] == rid_prime);
        assert(rid_prime == rid);
        
        // Now check that the updated sequences satisfy the condition
        assert(bools_ext[bools_end].is_Some());
        assert(bools_ext[bools_end].get_Some_0() == rid);
        assert(rids_ext[rids_end] == rid);
        
        // By lemma, the length of filtered sequences increases correctly
        lemma_seq_contains_after_push(bools, Option::Some(rid), Option::Some(rid));
        lemma_seq_contains_after_push(rids, rid, rid);
        
        // Apply the inductive hypothesis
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
        // The last element of bools was None, so nothing changes except the extension
        assert(bools_ext[bools_end].is_None());
        assert(bools_ext.take(bools_end) =~= bools.take(bools_end));
        assert(bools_ext.skip(bools_end) =~= bools.skip(bools_end).push(Option::Some(rid)));
        assert(rids_ext.take(rids_end) =~= rids.take(rids_end));
        assert(rids_ext.skip(rids_end) =~= rids.skip(rids_end).push(rid));
        
        // Apply the inductive hypothesis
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
}


}
