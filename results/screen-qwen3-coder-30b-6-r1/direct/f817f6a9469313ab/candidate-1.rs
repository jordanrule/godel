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
    if bools[bools_end - 1].is_Some() {
        // In this case, we know that rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
        // We want to show that rids_new[rids_end] == bools_new[bools_end - 1].get_Some_0()
        // which is equivalent to showing rid == rid, which is trivially true.
        assert(rids_new[rids_end] == rid);
        assert(bools_new[bools_end - 1] == Option::Some(rid));
        assert(rids_new[rids_end] == bools_new[bools_end - 1].get_Some_0());
        
        // Now we must verify the recursive condition holds
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
        ));
    } else {
        // In this case, the last element of bools is None, so the recursive call is unchanged
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end,
        ));
    }
}


}
