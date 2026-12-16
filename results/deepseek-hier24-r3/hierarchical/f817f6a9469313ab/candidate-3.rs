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

proof fn godel_subgoal_0(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    x: Option<ReqId>,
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
        rids_match(bools.push(x), rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(x),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools_end > bools_start);
        assert(bools_end - 1 < bools.len());
        assert(bools.push(x)[bools_end - 1] == bools[bools_end - 1]);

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
            assert(0 <= bools_start <= (bools_end - 1) as nat <= bools.len());
            assert(0 <= rids_start <= (rids_end - 1) as nat <= rids.len());
            godel_subgoal_0(
                bools,
                rids,
                x,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );
            assert(rids_match(
                bools.push(x),
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids[rids_end - 1] == bools.push(x)[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools.push(x),
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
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
            assert(0 <= bools_start <= (bools_end - 1) as nat <= bools.len());
            assert(0 <= rids_start <= rids_end <= rids.len());
            godel_subgoal_0(
                bools,
                rids,
                x,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );
            assert(rids_match(
                bools.push(x),
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(x)[bools_end - 1].is_Some());
            assert(rids_match(
                bools.push(x),
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    x: ReqId,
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
        rids_match(bools, rids.push(x), bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools,
            rids.push(x),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools_end > bools_start);
        assert(bools_end - 1 < bools.len());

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
            assert(0 <= bools_start <= (bools_end - 1) as nat <= bools.len());
            assert(0 <= rids_start <= (rids_end - 1) as nat <= rids.len());
            godel_subgoal_1(
                bools,
                rids,
                x,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );
            assert(rids_match(
                bools,
                rids.push(x),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids.push(x)[rids_end - 1] == rids[rids_end - 1]);
            assert(rids.push(x)[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools,
                rids.push(x),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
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
            assert(0 <= bools_start <= (bools_end - 1) as nat <= bools.len());
            assert(0 <= rids_start <= rids_end <= rids.len());
            godel_subgoal_1(
                bools,
                rids,
                x,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );
            assert(rids_match(
                bools,
                rids.push(x),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            assert(!bools[bools_end - 1].is_Some());
            assert(rids_match(
                bools,
                rids.push(x),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn rids_match_push_bools(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    x: Option<ReqId>,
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
        rids_match(bools.push(x), rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_0(
        bools,
        rids,
        x,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}

proof fn rids_match_push_rids(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    x: ReqId,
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
        rids_match(bools, rids.push(x), bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_1(
        bools,
        rids,
        x,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    rids_match_push_bools(
        bools,
        rids,
        Option::Some(rid),
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
    assert(bools_end <= bools.push(Option::Some(rid)).len());
    rids_match_push_rids(
        bools.push(Option::Some(rid)),
        rids,
        rid,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
