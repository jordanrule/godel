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
    if bools_end == bools_start {
        // Base case: empty sequence
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let bools_new = bools.push(Option::Some(rid));
        let rids_new = rids.push(rid);
        let bools_end_prev = (bools_end - 1) as nat;
        let rids_end_prev = (rids_end - 1) as nat;

        if bools[bools_end - 1].is_Some() {
            // The last element in bools was Some(rid), so we must have matched it
            assert(bools[bools_end - 1] == Option::Some(rid));
            assert(rids[rids_end - 1] == rid);

            // Inductive step: remove the last element from both sequences and check recursively
            assert(rids_match(bools, rids, bools_start, bools_end_prev, rids_start, rids_end_prev));

            // Now add the elements back and verify the property still holds
            // Prove bools_new.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len() + 1
            lemma_filter_push(bools, Option::Some(rid), |x: Option<ReqId>| x.is_Some());
            assert(bools_new.filter(|x: Option<ReqId>| x.is_Some()) =~= bools.filter(|x: Option<ReqId>| x.is_Some()).push(Option::Some(rid)));
            assert(bools_new.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len() + 1);

            // Prove rids_new.filter(|x: ReqId| true).len() == rids.filter(|x: ReqId| true).len() + 1
            lemma_filter_push(rids, rid, |x: ReqId| true);
            assert(rids_new.filter(|x: ReqId| true) =~= rids.filter(|x: ReqId| true).push(rid));
            assert(rids_new.filter(|x: ReqId| true).len() == rids.filter(|x: ReqId| true).len() + 1);

            // Verify the base case for the recursive call
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools was None, so we just extend with None
            // Prove bools_new.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len()
            lemma_filter_push(bools, Option::Some(rid), |x: Option<ReqId>| x.is_Some());
            assert(bools_new.filter(|x: Option<ReqId>| x.is_Some()) =~= bools.filter(|x: Option<ReqId>| x.is_Some()));
            assert(bools_new.filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());

            // Prove rids_new.filter(|x: ReqId| true).len() == rids.filter(|x: ReqId| true).len()
            lemma_filter_push(rids, rid, |x: ReqId| true);
            assert(rids_new.filter(|x: ReqId| true) =~= rids.filter(|x: ReqId| true));
            assert(rids_new.filter(|x: ReqId| true).len() == rids.filter(|x: ReqId| true).len());

            // Recursive call maintains the match property
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_prev, rids_start, rids_end));
        }
    }
}


}
