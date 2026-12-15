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
    
    // Case analysis on whether the last element of bools is Some(rid)
    if matches!(bools[bools_end - 1], Option::Some(_)) {
        assert(bools_new[bools_end as int].is_Some());
        assert(matches!(bools_new[bools_end as int], Option::Some(x) => x == rid));
        assert(rids_new[rids_end as int] == rid);
        
        // By the inductive hypothesis, we need to show that the prefix up to bools_end-1 matches
        // with the prefix up to rids_end-1
        rids_match_add_rid(
            bools.drop_last(),
            rids.drop_last(),
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
            rid,
        );
    } else {
        // The last element is None, so we just extend with None and continue matching
        assert(bools_new[bools_end as int].is_None());
        assert(rids_new[rids_end as int] == rid);
        // We don't need to change anything since the last element of bools was None
        // So the match should still hold
        assert(bools_new.drop_last() =~= bools);
        assert(rids_new.drop_last() =~= rids);
        reveal(rids_match);
        assert(rids_match(bools_new.drop_last(), rids_new.drop_last(), bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
    }

    // Now we have to show that the whole sequence matches
    reveal(rids_match);
    assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
}


}
