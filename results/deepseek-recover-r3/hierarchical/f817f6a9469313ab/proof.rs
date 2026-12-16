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
    rid: ReqId,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            if bools[bools_end - 1].is_Some() {
                (rids_end - 1) as nat
            } else {
                rids_end
            },
        ),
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
    let pushed_bools = bools.push(Option::Some(rid));
    let pushed_rids = rids.push(rid);
    let prev_bools_end: nat = (bools_end - 1) as nat;

    assert(pushed_bools.len() == bools.len() + 1);
    assert(pushed_rids.len() == rids.len() + 1);
    assert(bools_end - 1 < bools.len());
    assert(pushed_bools[bools_end - 1] == bools[bools_end - 1]);

    if bools[bools_end - 1].is_Some() {
        assert(rids_end > rids_start);
        assert(rids_end >= 1);
        assert(rids_end - 1 < rids.len());
        assert(pushed_rids[rids_end - 1] == rids[rids_end - 1]);
        assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
        assert(pushed_rids[rids_end - 1] == pushed_bools[bools_end - 1].get_Some_0());
        assert(rids_match(
            pushed_bools,
            pushed_rids,
            bools_start,
            prev_bools_end,
            rids_start,
            (rids_end - 1) as nat,
        ));
        assert(rids_match(
            pushed_bools,
            pushed_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(!pushed_bools[bools_end - 1].is_Some());
        assert(rids_match(
            pushed_bools,
            pushed_rids,
            bools_start,
            prev_bools_end,
            rids_start,
            rids_end,
        ));
        assert(rids_match(
            pushed_bools,
            pushed_rids,
            bools_start,
            bools_end,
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
        let prev: nat = (bools_end - 1) as nat;
        assert(bools_start <= prev);
        assert(prev < bools_end);
        assert(prev <= bools.len());
        assert(rids_start <= rids_end);

        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids_end >= 1);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                prev,
                rids_start,
                (rids_end - 1) as nat,
            ));

            godel_subgoal_1(
                bools,
                rids,
                bools_start,
                prev,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                prev,
                rids_start,
                (rids_end - 1) as nat,
            ));

            godel_subgoal_0(
                bools,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
                rid,
            );
        } else {
            assert(rids_match(
                bools,
                rids,
                bools_start,
                prev,
                rids_start,
                rids_end,
            ));

            godel_subgoal_1(
                bools,
                rids,
                bools_start,
                prev,
                rids_start,
                rids_end,
                rid,
            );

            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                prev,
                rids_start,
                rids_end,
            ));

            godel_subgoal_0(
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

proof fn lemma_rids_match_push_preserved(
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
    godel_subgoal_1(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        rid,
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
    lemma_rids_match_push_preserved(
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
