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
    
    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(bools_new.len() == bools.len() + 1);
        assert(rids_new.len() == rids.len() + 1);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let bools_end_prev = (bools_end - 1) as nat;
        let rids_end_prev = (rids_end - 1) as nat;
        
        if matches!(bools[bools_end - 1], Some(_)) {
            // The last element in bools is Some(rid)
            assert(bools_new[bools_end as int] === Option::Some(rid));
            assert(rids_new[rids_end as int] === rid);
            
            // By the precondition, we know that:
            // rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            // and rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
            
            // We want to show:
            // rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end)
            // which means:
            // rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end)
            
            // Since bools_new[bools_end - 1] is Some(rid) and bools[bools_end - 1] was also Some(rid),
            // and we already have rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1),
            // it remains to show the final step of matching.
            
            // Use the recursive call property of rids_match
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_prev, rids_start, rids_end_prev));
            let Some(x) = bools[bools_end - 1] else { unreachable!(); };
            assert(rids_new[rids_end_prev as int] === rids[rids_end_prev]);
            assert(bools_new[bools_end_prev as int] === bools[bools_end_prev]);
            assert(rids_new[rids_end_prev as int] == bools_new[bools_end_prev as int].get_Some_0());
        } else {
            // The last element in bools is None
            // Then rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end)
            // should hold, and since bools_new[bools_end - 1] is the same as bools[bools_end - 1],
            // we can proceed recursively.
            assert(bools_new[bools_end_prev as int] === bools[bools_end_prev]);
            assert(rids_new[rids_end_prev as int] === rids[rids_end_prev]);
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_prev, rids_start, rids_end));
        }
    }
}


}
