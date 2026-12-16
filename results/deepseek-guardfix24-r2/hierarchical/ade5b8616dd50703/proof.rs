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

pub proof fn godel_subgoal_0(
    bools1: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools1.len(),
        0 <= bools_start <= bools_end <= bools2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end),
        forall|i: nat| bools_start <= i < bools_end ==> bools1[i as int] == bools2[i as int],
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last: nat = (bools_end - 1) as nat;
        assert(bools_start <= last < bools_end);
        assert(bools1[last as int] == bools2[last as int]);
        if bools1[last as int].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools1[last as int].get_Some_0());
            assert(rids_match(
                bools1,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert forall|i: nat| bools_start <= i < last implies bools1[i as int] == bools2[i as int] by {
                assert(bools_start <= i < last);
                assert(i < bools_end);
                assert(bools1[i as int] == bools2[i as int]);
            };
            godel_subgoal_0(
                bools1,
                bools2,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );
            assert(bools2[last as int].is_Some());
            assert(bools2[last as int].get_Some_0() == bools1[last as int].get_Some_0());
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(rids_match(bools1, rids, bools_start, last, rids_start, rids_end));
            assert forall|i: nat| bools_start <= i < last implies bools1[i as int] == bools2[i as int] by {
                assert(bools_start <= i < last);
                assert(i < bools_end);
                assert(bools1[i as int] == bools2[i as int]);
            };
            godel_subgoal_0(
                bools1,
                bools2,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );
            assert(!bools2[last as int].is_Some());
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

pub proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    start: nat,
    end: nat,
)
    requires
        start <= end <= bools.len(),
    ensures
        forall|i: nat| start <= i < end ==> bools.push(Option::None)[i as int] == bools[i as int],
{
    let pushed: Seq<Option<ReqId>> = bools.push(Option::None);
    assert forall|i: nat| start <= i < end implies #[trigger] pushed[i as int] == bools[i as int] by {
        assert(i < bools.len());
        assert(i as int >= 0);
        assert((i as int) < bools.len() as int);
        assert(pushed.len() == bools.len() + 1);
        assert(pushed[i as int] == bools[i as int]);
    };
}

pub proof fn push_none_agrees_on_range(
    bools: Seq<Option<ReqId>>,
    start: nat,
    end: nat,
)
    requires
        start <= end <= bools.len(),
    ensures
        forall|i: nat| start <= i < end ==> bools.push(Option::None)[i as int] == bools[i as int],
{
    godel_subgoal_1(bools, start, end);
}

pub proof fn rids_match_congr_bools(
    bools1: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools1.len(),
        0 <= bools_start <= bools_end <= bools2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end),
        forall|i: nat| bools_start <= i < bools_end ==> bools1[i as int] == bools2[i as int],
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_0(
        bools1,
        bools2,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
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
    push_none_agrees_on_range(bools, bools_start, bools_end);
    rids_match_congr_bools(
        bools,
        bools.push(Option::None),
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
