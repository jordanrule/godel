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

pub proof fn check_last_element(
    bools: Seq<Option<ReqId>>,
    bools_end: nat,
    rid: ReqId,
) -> (result: bool)
    ensures
        result == bools[bools_end - 1].is_Some(),
{
    bools[bools_end - 1].is_Some()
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
        // Base case: both ranges are empty
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        // Inductive case
        let bools_new = bools.push(Option::Some(rid));
        let rids_new = rids.push(rid);
        let bools_end_prev = (bools_end - 1) as nat;
        let rids_end_prev = (rids_end - 1) as nat;

        let last_is_some = check_last_element(bools, bools_end, rid);

        if last_is_some {
            // The last element in bools is Some(rid)
            assert(bools_new[bools_end - 1] == Option::Some(rid));
            assert(bools_new[bools_end - 1].is_Some());
            assert(rids_new[rids_end - 1] == rid);
            assert(rids_new[rids_end - 1] == bools_new[bools_end - 1].get_Some_0());

            // Recurse on the prefix
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end_prev,
                rid,
            );

            // Now check that the postcondition holds
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // The last element in bools is None
            assert(bools_new[bools_end - 1] == Option::<ReqId>::None);
            assert(!bools_new[bools_end - 1].is_Some());

            // Recurse on the prefix
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end,
                rid,
            );

            // Now check that the postcondition holds
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
