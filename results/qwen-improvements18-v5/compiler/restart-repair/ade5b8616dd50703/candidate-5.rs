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
    let bools_pushed = bools.push(Option::None);
    if bools_end == bools_start {
        // Base case: empty sequence, nothing to do
        assert(bools_pushed == bools);
        assert(bools_pushed.filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()));
        assert(bools_pushed.len() == bools.len());
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        if last_bool.is_Some() {
            // The last element is Some(id), so we must match the id in rids
            assert(bools_pushed[last_idx] == last_bool);
            assert(bools_pushed[last_idx].is_Some());
            assert(bools_pushed[last_idx].get_Some_0() == last_bool.get_Some_0());
            assert(bools_pushed[last_idx] == bools[last_idx]);
            assert(bools_pushed.filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()));
            assert(bools_pushed.take(bools_end) == bools.take(bools_end));
            assert(bools_pushed.drop_last() == bools);
            assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element is None, so we don't change anything in rids
            assert(bools_pushed[last_idx] == last_bool);
            assert(bools_pushed.filter(|x: Option<ReqId>| x.is_Some()) == bools.filter(|x: Option<ReqId>| x.is_Some()));
            assert(bools_pushed.take(bools_end) == bools.take(bools_end));
            assert(bools_pushed.drop_last() == bools);
            assert(rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
