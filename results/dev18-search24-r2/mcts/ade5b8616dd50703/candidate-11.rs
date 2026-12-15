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
    assert(bools_end == bools_start || 
        (matches!(bools[bools_end - 1], Option::Some(_)) ==> 
            (rids_end > rids_start && 
             rids[rids_end - 1] == match bools[bools_end - 1] {
                 Option::Some(x) => x,
                 _ => arbitrary(),
             } &&
             rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat))) ||
        (matches!(bools[bools_end - 1], Option::None) ==> 
            rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end)));

    if bools_end == bools_start {
        // Base case: both ranges are empty, so the result should also be empty
        assert(rids_end == rids_start);
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_bool = bools[bools_end - 1];
        if matches!(last_bool, Option::Some(_)) {
            // The last element is Some(id), so we check the inductive hypothesis
            let id = match last_bool {
                Option::Some(x) => x,
                _ => arbitrary(),
            };
            assert(rids[rids_end - 1] == id);
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
            
            // Now consider bools.push(None) - the last element is None, so it doesn't match any rid
            // So rids_match should still hold without changes to rids_end
            assert(rids_match(bools.push(Option::None), rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == id);
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so we don't increment rids_end
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            // When pushing None, the last element is None, so we do not affect rids_end
            assert(rids_match(bools.push(Option::None), rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
