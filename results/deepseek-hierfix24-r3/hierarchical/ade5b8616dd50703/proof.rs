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

proof fn godel_subgoal_0(bools: Seq<Option<ReqId>>, i: int)
    requires
        0 <= i < bools.len(),
    ensures
        bools.push(Option::None)[i] == bools[i],
{
    assert(bools.push(Option::None).len() == bools.len() + 1);
    assert(bools.push(Option::None)[i] == bools[i]);
}

proof fn godel_subgoal_1(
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
        bools_end <= bools2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: int| bools_start <= i < bools_end ==> bools2[i] == bools1[i],
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let i: int = bools_end - 1;
        assert(bools_start <= i < bools_end);
        assert(bools2[i] == bools1[i]);
        assert forall|j: int| bools_start <= j < (bools_end - 1) as nat implies bools2[j] == bools1[j] by {
            assert(bools_start <= j < bools_end);
        }
        if bools1[i].is_Some() {
            assert(bools2[i].is_Some());
            assert(bools2[i].get_Some_0() == bools1[i].get_Some_0());
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools1[i].get_Some_0());
            assert(rids_match(
                bools1,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            godel_subgoal_1(
                bools1,
                bools2,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );
            assert(rids_match(
                bools2,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids[rids_end - 1] == bools2[i].get_Some_0());
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(!bools2[i].is_Some());
            assert(rids_match(
                bools1,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            godel_subgoal_1(
                bools1,
                bools2,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );
            assert(rids_match(
                bools2,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

proof fn lemma_push_none_index_below(
    bools: Seq<Option<ReqId>>,
    i: int,
)
    requires
        0 <= i < bools.len(),
    ensures
        bools.push(Option::None)[i] == bools[i],
{
    godel_subgoal_0(bools, i);
}

proof fn lemma_rids_match_prefix_extension(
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
        bools_end <= bools2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: int| bools_start <= i < bools_end ==> bools2[i] == bools1[i],
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_1(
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
    assert forall|i: int|
        bools_start <= i < bools_end implies bools.push(Option::None)[i] == bools[i]
    by {
        lemma_push_none_index_below(bools, i);
    }
    lemma_rids_match_prefix_extension(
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
