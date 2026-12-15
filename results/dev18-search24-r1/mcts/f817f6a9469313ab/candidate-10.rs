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
    
    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
        assert(new_rids.filter(|x: ReqId| x.is_Some()).len() == rids.filter(|x: ReqId| x.is_Some()).len());
        assert(new_bools.filter(|x: Option<ReqId>| x.is_Some()).len() == new_rids.filter(|x: ReqId| x.is_Some()).len());
    } else {
        // Recursive case
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        
        if matches!(last_bool, Some(_)) {
            assert(match last_bool {
                Some(x) => x == last_rid,
                None => false,
            });
            assert(new_bools[bools_end - 1] == Option::Some(rid));
            assert(new_rids[rids_end - 1] == rid);
            
            // Apply the inductive hypothesis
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
            // The last element is None, so we don't update rids
            rids_match_add_rid(
                bools.drop_last(),
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
        }
    }
}


}
