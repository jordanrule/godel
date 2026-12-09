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
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end) == true);
    } else {
        let last_idx = bools_end - 1;
        let bools_last = bools[last_idx];
        if bools_last.is_Some() {
            // The last element in bools is Some(id)
            assert(bools.push(Option::None)[last_idx] == bools_last);
            assert(bools.push(Option::None)[last_idx].is_Some() == bools_last.is_Some());
            assert(bools.push(Option::None).take(bools_end) == bools.take(bools_end));
            assert(bools.push(Option::None).take(bools_end).drop_last() == bools.take(bools_end).drop_last());
            assert(bools.push(Option::None).skip(0) == bools.push(Option::None));
            assert(bools.push(Option::None).skip(bools_end) == Seq::<Option<ReqId>>::empty());
            assert(bools.push(Option::None).skip(bools_end - 1) == Seq::<Option<ReqId>>::empty().push(Option::None));
            assert(bools.push(Option::None).skip(bools_end - 1).len() == 1);
            assert(bools.push(Option::None).skip(bools_end - 1).take(1) == Seq::<Option<ReqId>>::empty().push(Option::None));
            assert(bools.push(Option::None).take(1) == Seq::<Option<ReqId>>::empty().push(Option::None));
            assert(bools.push(Option::None).skip(bools_end - 1).take(1) == Seq::<Option<ReqId>>::empty().push(Option::None));
            assert(bools.push(Option::None).take(bools_end - 1) == bools.take(bools_end - 1));
            assert(bools.push(Option::None).take(bools_end - 1).len() == bools.take(bools_end - 1).len());
            assert(bools.push(Option::None).take(bools_end - 1).contains(Option::None) == false);
            assert(bools.push(Option::None).take(bools_end - 1).contains(bools_last) == bools.take(bools_end - 1).contains(bools_last));
            assert(bools.push(Option::None).take(bools_end - 1).contains(Option::None) == false);
            assert(bools.push(Option::None).take(bools_end - 1).contains(Option::None) == false);
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(bools.push(Option::None)[last_idx] == bools_last);
            assert(bools.push(Option::None).take(bools_end) == bools.take(bools_end));
            assert(bools.push(Option::None).take(bools_end).drop_last() == bools.take(bools_end).drop_last());
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end - 1, rids_start, rids_end));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
