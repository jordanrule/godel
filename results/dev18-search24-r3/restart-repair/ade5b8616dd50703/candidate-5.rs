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
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let bools_new = bools.push(Option::None);
        let bools_last = bools[last_idx];
        let rids_last = rids[rids_end - 1];

        if let Option::Some(_) = bools_last {
            // The last element in bools is Some(id)
            assert(bools_new[last_idx] === bools_last);
            assert(bools_new[last_idx].is_Some());
            assert(bools_new[last_idx].get_Some_0() === bools_last.get_Some_0());

            // By the inductive hypothesis, we can show that the prefix matches
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end - 1,
            );

            // Now show that adding None doesn't affect the matching property
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(bools_new[last_idx] === bools_last);
            assert(!bools_new[last_idx].is_Some());

            // Since the last element is None, it does not contribute to the rids match
            // So we just need to verify that the prefix matches correctly
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
            );
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
