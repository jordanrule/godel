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
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        let bools_tail = bools.drop_last();
        let rids_tail = rids.drop_last();
        let bools_tail_end = bools_end - 1;
        let rids_tail_end = rids_end - 1;

        // Case analysis based on whether the last element of bools is Some(rid)
        if bools[bools_end - 1].is_Some() {
            // The last element is Some(rid), so we must have rids[rids_end - 1] == rid
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_new == rids.push(rid));
            assert(bools_new == bools.push(Option::Some(rid)));

            // By inductive hypothesis, we know rids_match holds for the tail
            assert(rids_match(bools_tail, rids_tail, bools_start, bools_tail_end, rids_start, rids_tail_end));

            // Now we need to show that rids_match holds for the full sequences
            reveal(rids_match);
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so the rids sequence should remain unchanged
            assert(rids_new == rids.push(rid));
            assert(bools_new == bools.push(Option::Some(rid)));

            // By inductive hypothesis, we know rids_match holds for the tail
            assert(rids_match(bools_tail, rids_tail, bools_start, bools_tail_end, rids_start, rids_end));

            // Now we need to show that rids_match holds for the full sequences
            reveal(rids_match);
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
