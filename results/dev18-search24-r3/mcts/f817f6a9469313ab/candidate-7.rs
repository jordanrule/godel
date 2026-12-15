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
    
    // We will prove the result by unfolding the definition of rids_match
    // and showing that it holds for the new sequences.
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools.len() == bools.len() + 1);
        assert(new_rids.len() == rids.len() + 1);
        assert(new_bools_start == bools_start);
        assert(new_rids_start == rids_start);
        assert(new_bools_end == bools_end);
        assert(new_rids_end == rids_end);
        assert(new_bools == new_bools);
        assert(new_rids == new_rids);
        assert(new_bools.take(bools_end) == bools.take(bools_end));
        assert(new_rids.take(rids_end) == rids.take(rids_end));
        assert(new_bools.skip(bools_end) == bools.skip(bools_end));
        assert(new_rids.skip(rids_end) == rids.skip(rids_end));
        assert(new_bools[bools_end - 1] == Option::Some(rid));
        assert(new_rids[rids_end - 1] == rid);
        assert(new_bools[bools_end - 1] == Option::Some(rid));
        assert(new_rids[rids_end - 1] == rid);
        assert(new_bools.take(bools_end) == bools.take(bools_end));
        assert(new_rids.take(rids_end) == rids.take(rids_end));
        assert(new_bools.skip(bools_end) == bools.skip(bools_end));
        assert(new_rids.skip(rids_end) == rids.skip(rids_end));
        
        // The base case should hold directly.
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        let new_bools_end_minus_1 = (bools_end - 1) as nat;
        let new_rids_end_minus_1 = (rids_end - 1) as nat;
        
        if matches!(last_bool, Option::Some(_)) {
            // last_bool is Some(v), so we can extract the value
            let v = last_bool.get_Some_0();
            assert(last_rid == v);
            
            // By induction hypothesis, the recursive call holds
            assert(rids_match(
                bools,
                rids,
                bools_start,
                new_bools_end_minus_1,
                rids_start,
                new_rids_end_minus_1,
            ));
            
            // Now prove the new case
            // The last element of bools.push(Some(rid)) is Some(rid)
            // So we need to check that the last element of rids.push(rid) is rid
            // which is true by definition
            
            // Since we are adding a Some(rid) at the end, we must have:
            // 1. new_rids[new_rids_end - 1] == rid
            // 2. rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
            // This follows from our induction hypothesis.
            
            assert(new_rids[new_rids_end - 1] == rid);
            assert(new_bools[new_bools_end - 1] == Option::Some(rid));
            
            // Now unfold rids_match for the updated sequences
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
            // last_bool is None, so we do not increment rids_end
            assert(!matches!(last_bool, Option::Some(_)));
            
            // The induction step remains unchanged for the prefix
            assert(rids_match(
                bools,
                rids,
                bools_start,
                new_bools_end_minus_1,
                rids_start,
                rids_end,
            ));
            
            // We add a None to bools but no corresponding entry in rids
            // So rids_match should still hold with same rids_end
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


}
