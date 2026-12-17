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
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
)
    requires
        0 <= bs < be <= bools.len(),
        0 <= rs <= re <= rids.len(),
        bools[be - 1].is_Some(),
        rids_match(bools, rids, bs, be, rs, re),
    ensures
        re > rs,
        rids[re - 1] == bools[be - 1].get_Some_0(),
        rids_match(
            bools,
            rids,
            bs,
            (be - 1) as nat,
            rs,
            (re - 1) as nat,
        ),
{
    assert(be > bs);
    assert(re > rs);
    assert(be >= 1);
    assert(re >= 1);
    assert(0 <= bs <= (be - 1) as nat <= bools.len());
    assert(0 <= rs <= (re - 1) as nat <= rids.len());
    assert(rids[re - 1] == bools[be - 1].get_Some_0());
    assert(rids_match(
        bools,
        rids,
        bs,
        (be - 1) as nat,
        rs,
        (re - 1) as nat,
    ));
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
)
    requires
        0 <= bs < be <= bools.len(),
        0 <= rs <= re <= rids.len(),
        !bools[be - 1].is_Some(),
        rids_match(bools, rids, bs, be, rs, re),
    ensures
        rids_match(bools, rids, bs, (be - 1) as nat, rs, re),
{
    assert(be > bs);
    assert(be >= 1);
    assert(0 <= bs <= (be - 1) as nat <= bools.len());
    assert(0 <= rs <= re <= rids.len());
    assert(rids_match(bools, rids, bs, (be - 1) as nat, rs, re));
}

proof fn godel_subgoal_2(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
)
    requires
        0 <= bs < be <= bools.len(),
        0 <= rs < re <= rids.len(),
        bools[be - 1].is_Some(),
        rids[re - 1] == bools[be - 1].get_Some_0(),
        rids_match(bools, rids, bs, (be - 1) as nat, rs, (re - 1) as nat),
    ensures
        rids_match(bools, rids, bs, be, rs, re),
{
    assert(be > bs);
    assert(re > rs);
    assert(be >= 1);
    assert(re >= 1);
    assert(0 <= bs <= (be - 1) as nat <= bools.len());
    assert(0 <= rs <= (re - 1) as nat <= rids.len());
    assert(rids[re - 1] == bools[be - 1].get_Some_0());
    assert(rids_match(bools, rids, bs, (be - 1) as nat, rs, (re - 1) as nat));
    assert(rids_match(bools, rids, bs, be, rs, re));
}

proof fn godel_subgoal_3(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
)
    requires
        0 <= bs < be <= bools.len(),
        0 <= rs <= re <= rids.len(),
        !bools[be - 1].is_Some(),
        rids_match(bools, rids, bs, (be - 1) as nat, rs, re),
    ensures
        rids_match(bools, rids, bs, be, rs, re),
{
    assert(be > bs);
    assert(be >= 1);
    assert(0 <= bs <= (be - 1) as nat <= bools.len());
    assert(0 <= rs <= re <= rids.len());
    assert(rids_match(bools, rids, bs, (be - 1) as nat, rs, re));
    assert(rids_match(bools, rids, bs, be, rs, re));
}

proof fn godel_subgoal_4(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    rs: nat,
    re: nat,
    rid: ReqId,
)
    requires
        0 <= bs <= bools.len(),
        0 <= rs <= re <= rids.len(),
        rids_match(bools, rids, bs, bs, rs, re),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bs,
            bs,
            rs,
            re,
        ),
{
    assert(re == rs);
    assert(0 <= bs <= bools.push(Option::Some(rid)).len());
    assert(0 <= rs <= re <= rids.push(rid).len());
    assert(rids_match(
        bools.push(Option::Some(rid)),
        rids.push(rid),
        bs,
        bs,
        rs,
        re,
    ));
}

proof fn godel_subgoal_5(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
    rid: ReqId,
)
    requires
        0 <= bs < be <= bools.len(),
        0 <= rs < re <= rids.len(),
        bools[be - 1].is_Some(),
        rids[re - 1] == bools[be - 1].get_Some_0(),
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bs,
            (be - 1) as nat,
            rs,
            (re - 1) as nat,
        ),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bs,
            be,
            rs,
            re,
        ),
{
    let pushed_bools = bools.push(Option::Some(rid));
    let pushed_rids = rids.push(rid);

    assert(be >= 1);
    assert(re >= 1);
    assert(be - 1 < bools.len());
    assert(re - 1 < rids.len());
    assert(pushed_bools.len() == bools.len() + 1);
    assert(pushed_rids.len() == rids.len() + 1);

    assert(pushed_bools[be - 1] == bools[be - 1]);
    assert(pushed_rids[re - 1] == rids[re - 1]);

    assert(pushed_bools[be - 1].is_Some());
    assert(pushed_rids[re - 1] == pushed_bools[be - 1].get_Some_0());

    assert(0 <= bs < be <= pushed_bools.len());
    assert(0 <= rs < re <= pushed_rids.len());

    godel_subgoal_2(
        pushed_bools,
        pushed_rids,
        bs,
        be,
        rs,
        re,
    );
}

proof fn godel_subgoal_6(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
    rid: ReqId,
)
    requires
        0 <= bs < be <= bools.len(),
        0 <= rs <= re <= rids.len(),
        !bools[be - 1].is_Some(),
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bs,
            (be - 1) as nat,
            rs,
            re,
        ),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bs,
            be,
            rs,
            re,
        ),
{
    let pushed_bools = bools.push(Option::Some(rid));
    let pushed_rids = rids.push(rid);

    assert(be >= 1);
    assert(be - 1 < bools.len());
    assert(pushed_bools.len() == bools.len() + 1);
    assert(pushed_rids.len() == rids.len() + 1);

    assert(pushed_bools[be - 1] == bools[be - 1]);
    assert(!pushed_bools[be - 1].is_Some());

    assert(0 <= bs < be <= pushed_bools.len());
    assert(0 <= rs <= re <= pushed_rids.len());

    godel_subgoal_3(
        pushed_bools,
        pushed_rids,
        bs,
        be,
        rs,
        re,
    );
}

proof fn godel_subgoal_7(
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
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        godel_subgoal_4(
            bools,
            rids,
            bools_start,
            rids_start,
            rids_end,
            rid,
        );
    } else {
        assert(bools_end > bools_start);
        assert(bools_end >= 1);

        if bools[bools_end - 1].is_Some() {
            godel_subgoal_0(
                bools,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            );

            godel_subgoal_7(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            godel_subgoal_5(
                bools,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
                rid,
            );
        } else {
            godel_subgoal_1(
                bools,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            );

            godel_subgoal_7(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );

            godel_subgoal_6(
                bools,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
                rid,
            );
        }
    }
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

    godel_subgoal_7(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        rid,
    );

}


}
