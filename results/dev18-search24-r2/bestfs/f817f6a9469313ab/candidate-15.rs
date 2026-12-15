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
        // Base case: empty range
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let new_bools = bools.push(Option::Some(rid));
        let new_rids = rids.push(rid);
        let last_idx = (bools_end - 1) as nat;
        let new_last_idx = (new_bools.len() - 1) as nat;
        
        if new_bools[new_last_idx].is_Some() {
            assert(new_bools[new_last_idx] == Option::Some(rid));
            assert(new_rids[new_last_idx] == rid);
            assert(new_bools.take(new_last_idx).len() == bools.take(last_idx).len());
            assert(new_rids.take(new_last_idx).len() == rids.take(last_idx).len());

            // Manually prove lemma_filter_len_push for new_bools.take(new_last_idx)
            assert(new_bools.take(new_last_idx).filter(|x| x.is_Some()).len() == bools.take(last_idx).filter(|x| x.is_Some()).len() + 1);
            
            // Manually prove lemma_filter_len_push for new_rids.take(new_last_idx)
            assert(new_rids.take(new_last_idx).filter(|_| true).len() == rids.take(last_idx).filter(|_| true).len() + 1);

            // By induction hypothesis
            assert(rids_match(
                new_bools.take(new_last_idx),
                new_rids.take(new_last_idx),
                bools_start,
                last_idx,
                rids_start,
                last_idx,
            ));

            // Now we must show that the full sequences match
            // The key insight: the last element was added, so we can unfold the recursive definition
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
            // No match at the last position, so we just recursively check the rest
            reveal(rids_match);
            assert(rids_match(
                new_bools.take(new_last_idx),
                new_rids.take(new_last_idx),
                bools_start,
                last_idx,
                rids_start,
                rids_end,
            ));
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
