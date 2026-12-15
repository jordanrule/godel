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
    
    // We must show that rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end)
    // holds by unfolding the definition of rids_match.
    
    // Case analysis on whether bools_end == bools_start.
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_new_end == rids_new_start);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    // Since bools_end > bools_start, we have bools[bools_end - 1] is valid.
    let last_bool = bools[bools_end - 1];
    let last_rid = rids[rids_end - 1];

    // Case 1: bools[bools_end - 1] is Some(rid')
    if last_bool.is_Some() {
        // Then by the precondition, we know rids[rids_end - 1] == bools[bools_end - 1].get_Some_0().
        assert(last_rid == last_bool.get_Some_0());
        
        // By lemma_seq_contains_after_push, we know:
        // bools_new.contains(x) <==> bools.contains(x) || bools_new[len-1] == x
        // So bools_new.contains(Some(rid)) <==> bools.contains(Some(rid)) || bools_new[len-1] == Some(rid)
        // Which means bools_new.contains(Some(rid)) is true iff Some(rid) == Some(rid) (i.e., true).
        // But we're not directly using this in the logic, just reasoning about the recursive case.

        // Now consider the recursive call:
        // The recursive call should be:
        // rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
        // This is allowed because bools_start <= bools_end - 1 and rids_start <= rids_end - 1,
        // and both are within bounds since bools_end > bools_start.
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));

        // Now we unfold rids_match for the new sequences.
        reveal(rids_match);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Case 2: bools[bools_end - 1] is None.
        // In this case, rids_match does not require any matching between the last elements.
        // It recursively calls rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end).
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
        
        // After pushing Some(rid), we still don't touch the last element of bools,
        // so the recursive call remains valid.
        reveal(rids_match);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
