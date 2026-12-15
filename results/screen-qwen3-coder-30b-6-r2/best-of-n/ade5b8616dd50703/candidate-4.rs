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
    let bools_new = bools.push(Option::None);
    assert(bools_new.len() == bools.len() + 1);
    
    // Case analysis on whether the last element of bools is Some or None
    if matches!(bools[bools_end - 1], Option::Some(_)) {
        // The last element of bools is Some(id), so we have id in rids
        assert(bools_new[bools_end - 1] == bools[bools_end - 1]);
        assert(matches!(bools_new[bools_end - 1], Option::Some(_)));
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());

        // Since bools_end - 1 >= bools_start, we can apply the inductive hypothesis
        assert(bools_new.take(bools_end - 1) == bools.take(bools_end - 1));
        assert(bools_new.drop_last() == bools);

        // Now we check that the recursive call holds
        rids_match_add_none(
            bools.take(bools_end - 1),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        );

        // Check that we match on the full sequence now
        assert(bools_new.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
        assert(bools_new.filter(|x| x.is_Some()) == bools.filter(|x| x.is_Some()).push(Option::Some(rids[rids_end - 1])));
        assert(bools_new.filter(|x| x.is_Some()).len() == rids.len() - (rids_end - rids_start));
        assert(bools.filter(|x| x.is_Some()).len() == rids.len() - (rids_end - rids_start) - 1);
    } else {
        // The last element of bools is None, so we don't add anything to rids
        assert(bools_new[bools_end - 1] == Option::None);
        assert(!matches!(bools_new[bools_end - 1], Option::Some(_)));
        
        // The logic remains unchanged except for length
        assert(bools_new.take(bools_end - 1) == bools.take(bools_end - 1));
        assert(bools_new.drop_last() == bools);
        assert(bools_new.filter(|x| x.is_Some()) == bools.filter(|x| x.is_Some()));

        // Apply the inductive hypothesis
        rids_match_add_none(
            bools.take(bools_end - 1),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        );
    }
}


}
