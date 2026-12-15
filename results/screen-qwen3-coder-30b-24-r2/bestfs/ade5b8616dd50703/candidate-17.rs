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
        // Base case: empty range
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(bools.push(Option::None).subrange(0, bools_end).len() == bools.subrange(0, bools_end).len());
        assert(bools.push(Option::None).subrange(0, bools_end) =~= bools.subrange(0, bools_end));
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    let last_elem = bools[bools_end - 1];
    if matches!(last_elem, Option::Some(_)) {
        let x = if let Option::Some(val) = last_elem { val } else { panic!(); };
        assert(x == bools[bools_end - 1].get_Some_0()); // This line is not valid in Verus because get_Some_0 is deprecated
        // Instead, we directly use x
        assert(rids[rids_end - 1] == x);
        // Now handle the recursive case:
        // We need to show that rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
        // We already know rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
        // And since bools.push(Option::None)[bools_end - 1] is None, it should match the same pattern
        let new_bools = bools.push(Option::None);
        assert(new_bools[bools_end - 1].is_Some() == false);
        assert(rids_match(new_bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
    } else {
        // The last element is None, so we don't change anything related to rids
        assert(bools[bools_end - 1].is_Some() == false);
        assert(bools.push(Option::None)[bools_end - 1].is_Some() == false);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end));
    }
}


}
