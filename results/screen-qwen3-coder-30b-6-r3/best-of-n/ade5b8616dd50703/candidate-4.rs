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
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let new_bools = bools.push(Option::None);
        let last_idx = (bools_end - 1) as nat;
        let last_elem = bools[last_idx];
        let new_last_idx = (new_bools.len() - 1) as nat;

        // Case analysis on whether the last element is Some
        if let Option::Some(_) = last_elem {
            // The last element was Some(id), so we must check that the new sequence still matches
            assert(new_bools[new_last_idx].is_Some());
            assert(new_bools[new_last_idx].get_Some_0() == last_elem.get_Some_0());
            assert(rids[rids_end - 1] == last_elem.get_Some_0());

            // Recurse on the prefix
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                (rids_end - 1) as nat,
            );

            // Apply the lemma to relate the lengths after pushing
            assert(new_bools.take(new_bools.len() - 1).filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
            assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);

            // Now show that the recursive call implies the desired property
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element was None, so pushing another None doesn't change anything
            // Just recurse on the prefix
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
            );

            // Push distributes over addition for filtering
            assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
