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
        // Base case: empty sequence
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    let last_idx = (bools_end - 1) as nat;
    let last_bool = bools[last_idx];
    let last_rid = rids[rids_end - 1];

    if last_bool.is_Some() {
        // The last element in bools is Some(rid)
        assert(bools_new[last_idx] == last_bool);
        assert(bools_new[last_idx].is_Some());
        assert(bools_new[last_idx].get_Some_0() == last_bool.get_Some_0());

        // Prove that rids_match holds for the updated sequences
        assert(rids_new[rids_end - 1] == last_rid);
        assert(rids_new[rids_end - 1] == bools_new[last_idx].get_Some_0());

        // Now we can recursively apply the lemma
        assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
        rids_match_add_rid(bools, rids, bools_start, last_idx, rids_start, rids_end - 1, rid);
        
        // The recursive call already established the match for all elements except the new one
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element in bools is None
        assert(bools_new[last_idx] == last_bool);
        assert(!bools_new[last_idx].is_Some());

        // The new element is None, so no change in rids
        assert(rids_new == rids);

        // Recursively apply the lemma on the prefix
        assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
        rids_match_add_rid(bools, rids, bools_start, last_idx, rids_start, rids_end, rid);
        
        // Since the new element does not contribute to the matching, the result remains unchanged
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
