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
    let bools_end_prev = (bools_end - 1) as nat;
    let rids_end_prev = (rids_end - 1) as nat;

    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let bools_last = bools.spec_index((bools_end - 1) as int);
        if matches!(bools_last, Some(_)) {
            // The last element in bools is Some(rid), so we should have a matching rid in rids
            let Some(value) = bools_last else { unreachable!(); };
            assert(bools_new.spec_index((bools_end - 1) as int) === bools.spec_index((bools_end - 1) as int));
            assert(bools_new.spec_index(bools_end as int) === Option::Some(rid));
            assert(rids_new.spec_index((rids_end - 1) as int) === rids.spec_index((rids_end - 1) as int));
            assert(rids_new.spec_index(rids_end as int) === rid);
            assert(rids.spec_index((rids_end - 1) as int) === value);
            assert(rids_match(bools, rids, bools_start, bools_end_prev, rids_start, rids_end_prev));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_prev, rids_start, rids_end_prev));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None, so we just extend the range
            assert(rids_match(bools, rids, bools_start, bools_end_prev, rids_start, rids_end));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end_prev, rids_start, rids_end));
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
