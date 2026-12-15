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
        // Base case: both ranges are empty
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: bools_end > bools_start
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        let new_bools = bools.push(Option::Some(rid));
        let new_rids = rids.push(rid);
        let new_bools_end = bools_end;
        let new_rids_end = rids_end;

        if matches!(last_bool, Option::Some(_)) {
            // The last element in bools is Some(rid)
            let Option::Some(x) = last_bool else { panic!(); };
            assert(last_rid == x);
            assert(new_rids[new_rids_end] == rid);
            assert(new_bools[new_bools_end - 1] == Option::Some(rid));
            assert(new_rids[new_rids_end - 1] == last_rid);
            assert(new_bools[new_bools_end - 1] == last_bool);

            // Recursive call to rids_match
            rids_match_add_rid(
                bools.drop_last(),
                rids.drop_last(),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
        } else {
            // The last element in bools is None
            assert(new_bools[new_bools_end - 1] == Option::None);
            assert(new_rids[new_rids_end - 1] == last_rid);

            // Recursive call to rids_match
            rids_match_add_rid(
                bools.drop_last(),
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
        }
    }
}


}
