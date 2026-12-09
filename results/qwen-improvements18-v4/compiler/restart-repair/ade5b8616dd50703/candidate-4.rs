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
    let last_idx = (bools_end - 1) as nat;
    let bools_last = bools[last_idx];
    let bools_pushed_last = bools_pushed[last_idx];
    assert(bools_pushed_last == bools_last);
    if let Some(_) = bools_last {
        assert(bools_pushed_last.is_Some());
        assert(bools_pushed_last.get_Some_0() == bools_last.get_Some_0());
        assert forall|i| #![trigger bools_pushed[i]] 0 <= i < bools_end && i < bools_pushed.len() implies bools_pushed[i] == bools[i] by {
            assert(bools_pushed[i] == bools[i]);
        }
        assert(bools_pushed =~= bools + Seq::tracked_empty().push(Option::None));
        assert(bools_pushed.take(bools_end as int) == bools.take(bools_end as int));
        assert(bools_pushed.drop_last() == bools);
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end) == rids_match(bools_pushed.drop_last(), rids, bools_start, bools_end, rids_start, rids_end));
        assert(rids_match(bools_pushed.drop_last(), rids, bools_start, bools_end, rids_start, rids_end) == rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(bools_pushed_last.is_None());
        assert forall|i| #![trigger bools_pushed[i]] 0 <= i < bools_end && i < bools_pushed.len() implies bools_pushed[i] == bools[i] by {
            assert(bools_pushed[i] == bools[i]);
        }
        assert(bools_pushed =~= bools + Seq::tracked_empty().push(Option::None));
        assert(bools_pushed.take(bools_end as int) == bools.take(bools_end as int));
        assert(bools_pushed.drop_last() == bools);
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end) == rids_match(bools_pushed.drop_last(), rids, bools_start, bools_end, rids_start, rids_end));
        assert(rids_match(bools_pushed.drop_last(), rids, bools_start, bools_end, rids_start, rids_end) == rids_match(bools_pushed, rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
