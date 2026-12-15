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
    assert(new_bools[bools_end - 1] === bools[bools_end - 1]) by {
        lemma_seq_contains_after_push(bools, Option::None, bools[bools_end - 1]);
    };
    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(rids_end == rids_start);
        assert(new_bools.len() == bools.len() + 1);
        assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
        assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_bool = bools[bools_end - 1];
        if last_bool.is_Some() {
            // The last element in bools is Some(id)
            // So we need to check that the last element in rids matches
            assert(new_bools[bools_end - 1] === last_bool);
            assert(new_bools[bools_end - 1].is_Some());
            assert(rids[rids_end - 1] == last_bool.get_Some_0());
            // Now check the recursive case
            rids_match_add_none(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1);
        } else {
            // The last element in bools is None, so nothing changes in rids
            assert(!last_bool.is_Some());
            assert(new_bools[bools_end - 1] === last_bool);
            // Recursive call for the prefix
            rids_match_add_none(bools, rids, bools_start, bools_end - 1, rids_start, rids_end);
        }
    }
}


}
