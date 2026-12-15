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
    assert(bools_new.len() == bools.len() + 1);
    
    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_end == rids_start);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_idx = (bools_end - 1) as nat;
        let last_elem = bools[last_idx];
        if last_elem.is_Some() {
            // The last element in bools is Some(id)
            assert(bools_new[last_idx] == last_elem);
            assert(bools_new[last_idx].is_Some());
            assert(rids[rids_end - 1] == last_elem.get_Some_0());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            // Now we want to show that the property holds for bools_new
            // We know that bools_new[last_idx] is the same as bools[last_idx]
            // And that rids[rids_end - 1] matches bools[last_idx].get_Some_0()
            // So the recursive call should work as expected for bools_new and rids.
            // The key insight is that adding None at the end does not affect any previous elements,
            // so the matching behavior remains the same up until the last element.
            // The recursive call will match correctly because we're not changing anything in the
            // portion of bools that corresponds to the range [bools_start, bools_end - 1].
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(bools_new[last_idx] == last_elem);
            assert(!bools_new[last_idx].is_Some());
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
