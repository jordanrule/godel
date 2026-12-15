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
        // Base case: empty sequence
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: analyze the last element of bools
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if matches!(last_bool, Option::Some(_)) {
            // The last element is Some(id), so we must check that the corresponding id matches
            // and recursively verify the rest
            assert(bools.push(Option::None)[last_idx] === last_bool);
            assert(bools.push(Option::None).take(bools_end) === bools.take(bools_end).push(Option::None));
            assert(bools.push(Option::None).drop_last() === bools);
            assert(matches!(bools.push(Option::None)[last_idx], Option::Some(_)) === matches!(last_bool, Option::Some(_)));
            assert(match bools.push(Option::None)[last_idx] {
                Option::Some(x) => x,
                Option::None => arbitrary(),
            } === match last_bool {
                Option::Some(x) => x,
                Option::None => arbitrary(),
            });

            // Now, we can recursively apply the same logic:
            // We know that rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
            // implies that rids_match(bools.drop_last(), rids, bools_start, bools_end - 1, rids_start, rids_end - 1)
            // But since we're pushing None to the end, it doesn't affect the matching of previous elements.
            // So, we just need to show that the new last element does not interfere.
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so nothing changes about the matching
            assert(bools.push(Option::None)[last_idx] === last_bool);
            assert(bools.push(Option::None).take(bools_end) === bools.take(bools_end).push(Option::None));
            assert(bools.push(Option::None).drop_last() === bools);
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
