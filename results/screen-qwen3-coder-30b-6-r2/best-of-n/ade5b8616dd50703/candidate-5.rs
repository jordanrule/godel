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
    let new_bools = bools.push(Option::None);
    let new_bools_end = bools_end;
    let new_rids_end = rids_end;

    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools.take(new_bools_end) =~= bools.take(bools_end));
        assert(new_bools.drop_last().take(new_bools_end) =~= bools.take(bools_end));
        assert(new_bools[new_bools_end - 1].is_None());
        assert(rids_match(new_bools, rids, bools_start, new_bools_end, rids_start, new_rids_end));
    } else {
        // Inductive step
        let last_elem = bools[bools_end - 1];
        if last_elem.is_Some() {
            // The last element is Some, so it must match with the last rid
            assert(last_elem.get_Some_0() == rids[rids_end - 1]);
            assert(new_bools[new_bools_end - 1].is_None());
            assert(new_bools[new_bools_end - 1].is_None());
            assert(rids_match(new_bools, rids, bools_start, new_bools_end, rids_start, new_rids_end));

            // The rest of the sequence should still match
            rids_match_add_none(
                bools.drop_last(),
                rids,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
            );
        } else {
            // The last element is None, so we just drop it from the comparison
            assert(new_bools[new_bools_end - 1].is_None());
            assert(rids_match(new_bools, rids, bools_start, new_bools_end, rids_start, new_rids_end));
        }
    }
}


}
