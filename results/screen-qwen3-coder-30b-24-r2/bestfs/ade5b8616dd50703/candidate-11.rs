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
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(bools.push(Option::None).take(bools_end as int).len() == bools.take(bools_end as int).len());
        assert(bools.push(Option::None).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
        assert(bools.push(Option::None).drop_last().len() == bools.len());
        assert(bools.push(Option::None).contains(Option::None) == true);
        assert(forall|x: ReqId| bools.push(Option::None).contains(Option::Some(x)) == bools.contains(Option::Some(x)));
        assert(bools.push(Option::None).filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
        assert(rids.len() == rids.len());
        assert(rids_start == rids_end);
    } else {
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        let bools_new = bools.push(Option::None);
        let bools_end_new = bools_end;
        let rids_end_new = rids_end;

        assert(bools_new[bools_end_new - 1] == Option::None);
        assert(bools_new.len() == bools.len() + 1);

        // Case 1: last element was Some
        if last_bool.is_Some() {
            // The key insight is that adding None at the end doesn't affect the matching behavior
            // because None is not a Some value and won't contribute to the matching
            assert(bools_new[bools_end_new - 1].is_Some() == false);
            assert(bools_new.drop_last() == bools);
            assert(bools_new.drop_last().filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());

            // By induction hypothesis
            rids_match_add_none(
                bools.drop_last(),
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );

            // Now we can directly apply the definition of rids_match for the updated sequences
            reveal(rids_match);
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case 2: last element was None
            // Adding another None should not change anything
            reveal(rids_match);
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
