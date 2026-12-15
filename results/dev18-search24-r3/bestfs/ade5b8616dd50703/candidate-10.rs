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
        assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
        assert(rids_end == rids_start);
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if last_bool.is_Some() {
            // Case 1: last element is Some(id)
            assert(bools.push(Option::None)[last_idx] === last_bool);
            assert(bools.push(Option::None)[last_idx].is_Some() === last_bool.is_Some());
            assert(bools.push(Option::None)[last_idx].get_Some_0() === last_bool.get_Some_0());

            // The last element in the extended sequence is None, so it doesn't contribute to the filtered length
            // Manually prove the lemma_filter_len_push property
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len() + (if (|x: Option<ReqId>| x.is_Some())(Option::None) { 1int } else { 0int }));
            assert((|x: Option<ReqId>| x.is_Some())(Option::None) == false);
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());

            // Recurse on the prefix
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end - 1);
            
            // Now we must ensure that rids_match holds for the extended sequence
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case 2: last element is None
            assert(bools.push(Option::None)[last_idx] === last_bool);
            assert(!last_bool.is_Some());
            assert(!bools.push(Option::None)[last_idx].is_Some());

            // Since the last element is None, adding another None does not affect the filtered length
            // Manually prove the lemma_filter_len_push property
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len() + (if (|x: Option<ReqId>| x.is_Some())(Option::None) { 1int } else { 0int }));
            assert((|x: Option<ReqId>| x.is_Some())(Option::None) == false);
            assert(bools.push(Option::None).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());

            // Recurse on the prefix
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);

            // Now we must ensure that rids_match holds for the extended sequence
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
