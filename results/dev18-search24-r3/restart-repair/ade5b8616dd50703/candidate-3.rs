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
        // Base case: both ranges are empty
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(rids.len() == rids.len());
        assert(rids_end == rids_start);
        assert(bools.push(Option::None).take(bools_end as int).len() == bools.take(bools_end as int).len());
        assert(bools.push(Option::None).skip(bools_end as int).len() == bools.skip(bools_end as int).len());
        assert(bools.push(Option::None).drop_last().len() == bools.len());
        assert(bools.push(Option::None).last() == Option::None);
        assert(bools.push(Option::None).contains(Option::None));
    } else {
        // Inductive step
        let bools_new = bools.push(Option::None);
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];

        // Case analysis on the last element of bools
        if let Option::Some(_) = last_bool {
            // The last element of bools is Some(id)
            assert(bools_new[bools_end - 1] == last_bool);
            assert(matches!(bools_new[bools_end - 1], Option::Some(_)));
            assert(last_rid == last_bool.get_Some_0());

            // Recurse on the prefix
            rids_match_add_none(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat);
            // Now we know that rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
            // So by definition of rids_match, we have:
            // 1. rids_end - 1 == rids_start (since bools_end - 1 == bools_start)
            // But this is not necessarily true in general, so we must be more careful.
            // Actually, we can directly use the fact that the premise holds and that the last element
            // of bools_new is None, which does not affect the matching.
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element of bools is None
            assert(bools_new[bools_end - 1] == last_bool);
            assert(!matches!(bools_new[bools_end - 1], Option::Some(_)));
            // Recurse on the prefix
            rids_match_add_none(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end);
            // Now we know that rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end)
            // Again, since the last element is None, it should not affect the result.
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
