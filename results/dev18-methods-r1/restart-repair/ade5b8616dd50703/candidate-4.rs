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
    let last_idx = (bools_end - 1) as nat;
    if bools_end == bools_start {
        // Base case: empty sequence
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(bools.push(Option::None).take(bools_end as int) == bools.take(bools_end as int));
        assert(bools.push(Option::None).drop_last() == bools);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step
        let bools_new = bools.push(Option::None);
        let bools_tail = bools.take((bools_end - 1) as int);
        let bools_new_tail = bools_new.take((bools_end - 1) as int);
        let rids_tail = rids.take(rids_end as int);
        let rids_new = rids;

        if bools[last_idx].is_Some() {
            assert(bools_new[last_idx] === bools[last_idx]);
            assert(bools_new[last_idx].is_Some());
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(!bools[last_idx].is_Some());
            assert(bools_new[last_idx] === Option::None);
            assert(bools_new_tail == bools_tail);
            assert(rids_match(bools_new_tail, rids_tail, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
