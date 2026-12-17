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
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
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

            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            assert(bools.push(Option::Some(rid))[bools_end - 1]
                == bools[bools_end - 1]);
            assert(rids.push(rid)[rids_end - 1] == rids[rids_end - 1]);
            assert(rids.push(rid)[rids_end - 1]
                == bools.push(Option::Some(rid))[bools_end - 1].get_Some_0());

            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            godel_subgoal_1(
                bools,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            );

            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );

            assert(bools.push(Option::Some(rid))[bools_end - 1]
                == bools[bools_end - 1]);
            assert(!bools.push(Option::Some(rid))[bools_end - 1].is_Some());

            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
