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
        // Base case: empty sequence
        assert(bools.push(Option::None) === bools);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Non-empty case: split into two subcases based on the last element of bools
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx as int];
        match last_bool {
            Some(id) => {
                // The last element is Some(id), so we must have a matching id in rids
                assert(bools[last_idx as int] === Some(id));
                assert(bools.push(Option::None)[last_idx as int] === Some(id));
                assert(bools.push(Option::None)[bools_end as int] === Option::None);
                assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
                assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end));
                assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
            }
            None => {
                // The last element is None, so no corresponding rids element
                assert(bools[last_idx as int] === None);
                assert(bools.push(Option::None)[last_idx as int] === None);
                assert(bools.push(Option::None)[bools_end as int] === Option::None);
                assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
                assert(rids_match(bools.push(Option::None), rids, bools_start, last_idx, rids_start, rids_end));
                assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
            }
        }
    }
}


}
