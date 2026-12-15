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

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    reveal(rids_match);
    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);

    if bools_end == bools_start {
        // Base case: empty sequences
        assert(bools_new == bools.push(Option::Some(rid)));
        assert(rids_new == rids.push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case
        let last_bools = bools[bools_end - 1];
        let last_rids = rids[rids_end - 1];

        if last_bools.is_Some() {
            assert(last_bools.get_Some_0() == last_rids);
            assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end - 1, rids_start, rids_end - 1));

            // Use lemma to show that appending the element doesn't change the match property
            assert(rids_new.filter(|x: ReqId| true) == rids.filter(|x: ReqId| true).push(rid));
            assert(bools_new.filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()).push(Option::Some(rid)));

            // Apply lemma about length preservation under filtering
            vstd::seq_lib::lemma_filter_len_push(bools, |x: Option<ReqId>| x.is_Some(), Option::Some(rid));
            vstd::seq_lib::lemma_filter_len_push(rids, |x: ReqId| true, rid);

            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(rids_match(bools_new, rids_new, bools_start, bools_end - 1, rids_start, rids_end));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}