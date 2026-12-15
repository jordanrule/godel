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
    assert forall|i: int| #[trigger] bools[i] == bools[i];
    assert(bools[bools_end - 1] is Some => bools[bools_end - 1].get_Some_0() == bools[bools_end - 1].get_Some_0());
    assert(bools[bools_end - 1] is None ==> true);
    if bools[bools_end - 1] is Some {
        // The last element in bools is Some(_), so we must have rids_end > rids_start and
        // rids[rids_end - 1] == bools[bools_end - 1].get_Some_0().
        // After pushing None, the last element of bools becomes None, so the recursive call
        // will be for the same range but without the last element of bools, and with one fewer
        // elements in rids, which matches the original behavior.
        assert(bools.push(Option::None)[bools_end - 1] is Some == bools[bools_end - 1] is Some);
        assert(bools.push(Option::None)[bools_end - 1].get_Some_0() == bools[bools_end - 1].get_Some_0());
        assert(rids_match(bools.push(Option::None), rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
    } else {
        // The last element in bools is None, so it doesn't affect the rids matching.
        // After pushing None, the behavior remains the same.
        assert(bools.push(Option::None)[bools_end - 1] is Some == bools[bools_end - 1] is Some);
        assert(rids_match(bools.push(Option::None), rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
    }
}


}
