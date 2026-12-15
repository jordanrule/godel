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

    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_end == rids_start);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    // Inductive case: non-empty range
    let last_idx = (bools_end - 1) as nat;
    let last_elem = bools[last_idx];
    let new_last_idx = (bools_new.len() - 1) as nat;
    let new_last_elem = bools_new[new_last_idx];

    assert(new_last_elem === Option::None);
    assert(bools_new.take(bools_end) =~= bools.take(bools_end));

    if last_elem.is_Some() {
        // The last element in bools was Some(id), so we should check that
        // rids_match still holds for the new sequence.
        assert(last_elem.get_Some_0() == bools[last_idx]);
        assert(bools_new.drop_last() =~= bools);
        assert(rids_match(bools_new.drop_last(), rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
        assert(rids[rids_end - 1] == last_elem.get_Some_0());
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element was None, so we just extend the sequence with another None.
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
