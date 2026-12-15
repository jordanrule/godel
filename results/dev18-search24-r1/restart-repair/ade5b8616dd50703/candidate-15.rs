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

pub proof fn rids_match_add_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
{
    reveal(rids_match);
    let bools_new = bools.push(Option::None);
    let last_idx = (bools_end - 1) as nat;
    
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools_new == bools);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: non-empty range
        let bools_last = bools[last_idx];
        if bools_last.is_Some() {
            // The last element in bools is Some(id)
            let id = bools_last.get_Some_0();
            assert(bools_new[last_idx] === bools_last);
            assert(bools_new[last_idx].is_Some());
            assert(rids[last_idx] == id);
            
            // Prove that the prefix matches
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            
            // Now we must verify that pushing None does not affect the prefix
            assert(bools_new.take(last_idx as int) =~= bools.take(last_idx as int));
            assert(bools_new.drop_last() =~= bools);
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, (rids_end - 1) as nat));
            
            // The last element of bools_new is None, so it shouldn't contribute to matching
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(bools_new[last_idx] === bools_last);
            assert(!bools_new[last_idx].is_Some());
            
            // The prefix should still match
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(bools_new.take(last_idx as int) =~= bools.take(last_idx as int));
            assert(bools_new.drop_last() =~= bools);
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
            
            // Since the last element is None, the total length remains unchanged
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}