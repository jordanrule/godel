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
        // Base case: empty range
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case
        let last_bool_idx = (bools_end - 1) as nat;
        let last_rid_idx = (rids_end - 1) as nat;
        reveal(rids_match);
        let last_bool = bools.spec_index((bools_end - 1) as int);
        if matches!(last_bool, Option::Some(_)) {
            // The last element in bools is Some(rid)
            let rid_at_end = last_bool.get_Some_0();
            assert(bools.spec_index((bools_end - 1) as int) == Option::Some(rid_at_end));
            assert(rids.spec_index((rids_end - 1) as int) == rid_at_end);
            assert(bools.push(Option::Some(rid)).spec_index((bools_end - 1) as int) == Option::Some(rid_at_end));
            assert(rids.push(rid).spec_index((rids_end - 1) as int) == rid_at_end);
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last_bool_idx,
                rids_start,
                last_rid_idx,
            ));
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                last_bool_idx,
                rids_start,
                last_rid_idx,
            ));
        } else {
            // The last element in bools is None
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last_bool_idx,
                rids_start,
                rids_end,
            ));
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                last_bool_idx,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
