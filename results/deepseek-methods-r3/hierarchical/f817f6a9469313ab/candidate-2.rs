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
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    b: Option<ReqId>,
    r: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(b),
            rids.push(r),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(bools_end <= bools.push(b).len());
        assert(rids_end <= rids.push(r).len());
        assert(rids_match(
            bools.push(b),
            rids.push(r),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools_end >= 1);
        assert(bools_end - 1 < bools.len());
        let last_b = bools[bools_end - 1];
        assert(bools.push(b)[bools_end - 1] == last_b);

        if last_b.is_Some() {
            assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
                == (rids_end > rids_start
                    && rids[rids_end - 1] == last_b.get_Some_0()
                    && rids_match(
                        bools,
                        rids,
                        bools_start,
                        (bools_end - 1) as nat,
                        rids_start,
                        (rids_end - 1) as nat,
                    )));
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == last_b.get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            godel_subgoal_0(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                b,
                r,
            );

            assert(rids_end - 1 < rids.len());
            assert(rids.push(r)[rids_end - 1] == rids[rids_end - 1]);
            assert(bools.push(b)[bools_end - 1].is_Some());
            assert(bools.push(b)[bools_end - 1].get_Some_0() == last_b.get_Some_0());
            assert(bools_end <= bools.push(b).len());
            assert(rids_end <= rids.push(r).len());
            assert(rids_match(
                bools.push(b),
                rids.push(r),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
                == rids_match(
                    bools,
                    rids,
                    bools_start,
                    (bools_end - 1) as nat,
                    rids_start,
                    rids_end,
                ));
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));

            godel_subgoal_0(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                b,
                r,
            );

            assert(!bools.push(b)[bools_end - 1].is_Some());
            assert(bools_end <= bools.push(b).len());
            assert(rids_end <= rids.push(r).len());
            assert(rids_match(
                bools.push(b),
                rids.push(r),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn rids_match_append_preserves(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    b: Option<ReqId>,
    r: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(b),
            rids.push(r),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    godel_subgoal_0(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        b,
        r,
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
    rids_match_append_preserves(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        Option::Some(rid),
        rid,
    );
}


}
