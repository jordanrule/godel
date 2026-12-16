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

proof fn godel_subgoal_0(bools: Seq<Option<ReqId>>, bools_end: nat)
    requires
        0 < bools_end <= bools.len(),
    ensures
        bools.push(Option::None)[bools_end - 1] == bools[bools_end - 1],
{
    assert(0 <= bools_end - 1 < bools.len());
    assert(bools.push(Option::None)[bools_end - 1] == bools[bools_end - 1]);
}

proof fn godel_subgoal_2(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        (bools[bools_end - 1].is_Some() ==> (
            rids_end > rids_start
            && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            && rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
    ensures
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
{
    if bools[bools_end - 1].is_Some() {
        assert(rids_end > rids_start);
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
        assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
    }
}

proof fn godel_subgoal_3(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        bools_start == bools_end && 0 <= bools_start && bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end),
{
    assert(bools_start == bools_end);
    assert(rids_end == rids_start);
    assert(0 <= bools_start <= bools_end <= bools.push(Option::None).len());
    assert(rids_match(
        bools.push(Option::None),
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    ));
}

proof fn godel_subgoal_4(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        (bools[bools_end - 1].is_Some() ==> (
            rids_end > rids_start
            && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            && rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
        (bools[bools_end - 1].is_Some() ==> rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
    ensures
        rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    godel_subgoal_0(bools, bools_end);
    assert(bools.push(Option::None)[bools_end - 1] == bools[bools_end - 1]);
    assert(bools_start < bools_end <= bools.push(Option::None).len());

    if bools[bools_end - 1].is_Some() {
        assert(bools.push(Option::None)[bools_end - 1].is_Some());
        assert(
            bools.push(Option::None)[bools_end - 1].get_Some_0()
                == bools[bools_end - 1].get_Some_0()
        );
        assert(rids_end > rids_start);
        assert(
            rids[rids_end - 1]
                == bools.push(Option::None)[bools_end - 1].get_Some_0()
        );
        assert(rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
        godel_subgoal_2(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        );
    } else {
        assert(!bools.push(Option::None)[bools_end - 1].is_Some());
        assert(rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
        godel_subgoal_2(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        );
    }
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        (bools[bools_end - 1].is_Some() ==> (
            rids_end > rids_start
            && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            && rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
{
    assert(bools_start < bools_end);
    if bools[bools_end - 1].is_Some() {
        assert(rids_end > rids_start);
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
    } else {
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
    }
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        (bools[bools_end - 1].is_Some() ==> (
            rids_end > rids_start
            && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            && rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
{
    assert(bools_start < bools_end);
    if bools[bools_end - 1].is_Some() {
        assert(rids_end > rids_start);
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
    } else {
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
    }
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        (bools[bools_end - 1].is_Some() ==> (
            rids_end > rids_start
            && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            && rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
{
    assert(bools_start < bools_end);
    if bools[bools_end - 1].is_Some() {
        assert(rids_end > rids_start);
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
    } else {
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
    }
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        (bools[bools_end - 1].is_Some() ==> (
            rids_end > rids_start
            && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            && rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            )
        )) && (!bools[bools_end - 1].is_Some() ==> rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        )),
{
    assert(bools_start < bools_end);
    if bools[bools_end - 1].is_Some() {
        assert(rids_end > rids_start);
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
    } else {
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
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
    if bools_start == bools_end {
        godel_subgoal_3(bools, rids, bools_start, bools_end, rids_start, rids_end);
    } else {
        assert(bools_start < bools_end);
        godel_subgoal_1(bools, rids, bools_start, bools_end, rids_start, rids_end);

        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids_end - 1 >= rids_start);
            assert(bools_end - 1 >= bools_start);
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );
            godel_subgoal_4(bools, rids, bools_start, bools_end, rids_start, rids_end);
        } else {
            assert(bools_end - 1 >= bools_start);
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );
            godel_subgoal_4(bools, rids, bools_start, bools_end, rids_start, rids_end);
        }
    }
}


}
