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

pub proof fn lemma_filter_len_push_helper(
    s: Seq<Option<ReqId>>,
    p: spec_fn(Option<ReqId>) -> bool,
    elem: Option<ReqId>,
) {
    lemma_filter_len_push(s, p, elem);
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
    assert(bools_new.len() == bools.len() + 1);

    // Case analysis on whether the last element of bools is Some or None
    if bools[bools_end - 1].is_Some() {
        // In this case, we know that bools[bools_end - 1] is Some(v) for some v.
        // The last element of bools_new is None, so the recursive call should not
        // consider it as part of the matching sequence.
        let v = bools[bools_end - 1].get_Some_0();
        assert(bools_new[bools_end - 1] == Some(v));
        assert(bools_new[bools_new.len() - 1] == Option::None);
        assert(rids[rids_end - 1] == v);
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));

        // Apply lemma to show length consistency after pushing None
        lemma_filter_len_push_helper(bools.take(bools_end), |x| x.is_Some(), Option::None);
        assert(bools_new.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());

        // Now verify the recursive call matches the expected structure
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // In this case, bools[bools_end - 1] is None.
        // Adding another None at the end does not affect the matching.
        assert(bools_new[bools_new.len() - 1] == Option::None);
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));

        // Apply lemma to show length consistency after pushing None
        lemma_filter_len_push_helper(bools.take(bools_end), |x| x.is_Some(), Option::None);
        assert(bools_new.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());

        // Now verify the recursive call matches the expected structure
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    }
}

}