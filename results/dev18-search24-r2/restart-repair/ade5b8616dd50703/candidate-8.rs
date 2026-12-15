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
    if bools_end == bools_start {
        // Base case: both sequences are empty
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_tail = bools.skip(last_idx as int);
        let bools_new_tail = bools.push(Option::None).skip(last_idx as int);
        
        assert(bools_tail.len() == 1);
        assert(bools_new_tail.len() == 1);

        // Case split on whether the last element in bools is Some
        match bools[last_idx] {
            Option::Some(id) => {
                // The last element in bools was Some(id)
                // So we should have matched rids[rids_end - 1] == id
                assert(rids[rids_end - 1] == id);
                // When we append None to bools, the last element is now None,
                // so the recursive call should be without changing rids_end
                assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end));
            },
            Option::None => {
                // The last element in bools was None
                // So no matching is expected for this element
                // and we just recursively check with same rids_end
                assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end));
            }
        }

        // Now verify that the recursive calls hold the right property
        if bools[last_idx].is_Some() {
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, (rids_end - 1) as nat));
            assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, (rids_end - 1) as nat));
        } else {
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end));
        }
    }
}

}