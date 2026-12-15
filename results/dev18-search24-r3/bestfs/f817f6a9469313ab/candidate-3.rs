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
    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);
    let p = |x: Option<ReqId>| x.is_Some();
    
    // Case analysis on whether bools_end == bools_start
    if bools_end == bools_start {
        assert(bools_new.filter(p).len() == bools.filter(p).len());
        assert(rids_new.filter(|x| x == rid).len() == rids.filter(|x| x == rid).len());
        assert(rids_new.len() == rids.len());
    } else {
        // The last element in bools is Some(rid), so we need to check the recursive case
        if bools[bools_end - 1].is_Some() {
            assert(bools_new.filter(p).len() == bools.filter(p).len() + 1);
            assert(rids_new.filter(|x| x == rid).len() == rids.filter(|x| x == rid).len() + 1);
            assert(rids_new.len() == rids.len() + 1);
            assert(rids_new[rids_new.len() - 1] == rid);
            assert(bools_new[bools_new.len() - 1] == Option::Some(rid));
        } else {
            assert(bools_new.filter(p).len() == bools.filter(p).len());
            assert(rids_new.filter(|x| x == rid).len() == rids.filter(|x| x == rid).len());
        }
    }

    // Use the lemma to relate lengths after pushing elements
    lemma_filter_len_push(bools, p, Option::Some(rid));
    lemma_filter_len_push(rids, |x| x == rid, rid);

    // Since bools_end > bools_start, we know that bools_end - 1 >= bools_start
    // So we can proceed with the recursive case
    if bools_end != bools_start {
        let new_bools_start = bools_start;
        let new_bools_end = bools_end - 1;
        let new_rids_start = rids_start;
        let new_rids_end = rids_end - 1;
        
        if bools[new_bools_end].is_Some() {
            assert(rids[new_rids_end] == bools[new_bools_end].get_Some_0());
        }
        
        // By the inductive hypothesis, the recursive call holds
        rids_match_add_rid(bools, rids, new_bools_start, new_bools_end, new_rids_start, new_rids_end, rid);
    }
}


}
