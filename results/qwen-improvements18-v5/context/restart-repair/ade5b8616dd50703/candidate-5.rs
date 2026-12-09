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
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(bools.push(Option::None).filter(|x| x.is_some()).len() == bools.filter(|x| x.is_some()).len());
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: non-empty sequence
        let last_idx = bools_end - 1;
        let last_bool = bools[last_idx];
        if last_bool.is_some() {
            // The last element is Some(id), so we need to check the recursive condition
            assert(bools.push(Option::None)[last_idx] == last_bool);
            assert(bools.push(Option::None)[last_idx].is_some());
            assert(bools.push(Option::None).take(bools_end as int).len() == bools.take(bools_end as int).len() + 1);
            assert(bools.push(Option::None).filter(|x| x.is_some()).len() == bools.filter(|x| x.is_some()).len() + 1);
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so the recursive call does not change the rids sequence
            assert(bools.push(Option::None)[last_idx] == last_bool);
            assert(bools.push(Option::None).take(bools_end as int).len() == bools.take(bools_end as int).len() + 1);
            assert(bools.push(Option::None).filter(|x| x.is_some()).len() == bools.filter(|x| x.is_some()).len());
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
