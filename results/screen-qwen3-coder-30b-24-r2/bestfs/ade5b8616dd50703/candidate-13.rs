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
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools_new == bools);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as int;
        let last_elem = bools.spec_index(last_idx);
        if last_elem.is_Some() {
            // The last element is Some(id), so we must check that the new sequence still matches
            assert(bools_new.spec_index(last_idx) === last_elem);
            assert(bools_new.spec_index(last_idx).is_Some());
            assert(bools_new.spec_index(last_idx).get_Some_0() === last_elem.get_Some_0());
            assert(rids[rids_end - 1] === last_elem.get_Some_0());
            assert(rids_match(bools, rids, bools_start, last_idx as nat, rids_start, rids_end - 1));
            assert(rids_match(bools_new, rids, bools_start, last_idx as nat, rids_start, rids_end - 1));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so the match should remain unchanged
            assert(rids_match(bools, rids, bools_start, last_idx as nat, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, last_idx as nat, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
