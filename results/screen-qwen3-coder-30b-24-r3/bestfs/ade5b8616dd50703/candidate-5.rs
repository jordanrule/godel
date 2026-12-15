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
        assert(bools.push(Option::None)[(bools_end - 1) as int] === Option::None);
        assert(bools.push(Option::None).filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
        assert(bools.push(Option::None).filter(|x| x.is_Some()).drop_last().len() == bools.filter(|x| x.is_Some()).len());
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive step
        let last_bool = bools[bools_end - 1];
        if matches!(last_bool, Option::Some(_)) {
            // The last element is Some(id), so we must check that it still matches correctly after appending None
            assert(bools_end > bools_start);
            assert(bools_end - 1 >= bools_start);
            assert(rids_end > rids_start);
            let id = last_bool.get_Some_0();
            assert(rids[rids_end - 1] == id);

            // Now we append None to bools
            let new_bools = bools.push(Option::None);

            // Check if the last element of new_bools is None, which should not affect matching
            assert(new_bools[(bools_end - 1) as int] == last_bool);

            // Recursively ensure correctness of remaining elements
            rids_match_add_none(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat);

            // Check consistency with the new sequence
            assert(new_bools.len() == bools.len() + 1);
            assert(new_bools[(bools_end - 1) as int] == last_bool);
            assert(new_bools[(bools_end) as int] == Option::None);

            // The recursive call ensures that the prefix up to bools_end - 1 is consistent
            // Since we append None, the matching should remain valid for the same indices
            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));

        } else {
            // The last element is None, so appending another None does not change anything significant
            assert(bools_end > bools_start);
            assert(bools_end - 1 >= bools_start);

            // Append None to bools
            let new_bools = bools.push(Option::None);

            // Recursively check the rest
            rids_match_add_none(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end);

            // Ensure consistency
            assert(new_bools.len() == bools.len() + 1);
            assert(new_bools[(bools_end - 1) as int] == last_bool);
            assert(new_bools[(bools_end) as int] == Option::None);

            assert(rids_match(new_bools, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
