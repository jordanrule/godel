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
    let new_bools = bools.push(Option::Some(rid));
    let new_rids = rids.push(rid);
    let bools_end_minus_one = (bools_end - 1) as nat;
    let rids_end_minus_one = (rids_end - 1) as nat;

    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(new_bools == bools);
        assert(new_rids == rids);
        assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
        assert(new_rids.filter(|x| true).len() == rids.filter(|x| true).len());
        assert(new_rids == rids);
    } else {
        // Recursive case: we have at least one element
        if bools[bools_end - 1].is_Some() {
            // The last element in bools is Some(rid)
            assert(new_bools[bools_end] == Option::Some(rid));
            assert(new_rids[rids_end] == rid);
            assert(new_bools.take(bools_end).filter(|x| x.is_Some()) == bools.take(bools_end).filter(|x| x.is_Some()));
            assert(new_rids.take(rids_end) == rids.take(rids_end));
            assert(new_bools[bools_end - 1].is_Some());
            assert(new_rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_minus_one,
                rids_start,
                rids_end_minus_one,
                rid,
            );
        } else {
            // The last element in bools is None
            assert(new_bools[bools_end - 1] == bools[bools_end - 1]);
            assert(new_rids[rids_end - 1] == rids[rids_end - 1]);
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                bools_end_minus_one,
                rids_start,
                rids_end,
                rid,
            );
        }
    }

    // Prove that the result matches the expected behavior
    assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
    assert(new_rids.filter(|x| true).len() == rids.filter(|x| true).len() + 1);

    // Now verify that all conditions hold for the updated sequences
    assert(forall|i: nat| 0 <= i < bools_end - bools_start ==> 
           (new_bools.take(bools_end).skip(bools_start)[i].is_Some() <==> 
            new_rids.take(rids_end).skip(rids_start)[i] == new_bools.take(bools_end).skip(bools_start)[i].get_Some_0())
    );
    
    // Finally, check the specific condition required by the postcondition
    assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
}


}
