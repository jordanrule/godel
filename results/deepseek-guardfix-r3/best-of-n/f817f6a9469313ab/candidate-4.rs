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

proof fn rids_match_prefix_congruence(
    bools1: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids1: Seq<ReqId>,
    rids2: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools1.len(),
        0 <= bools_start <= bools_end <= bools2.len(),
        0 <= rids_start <= rids_end <= rids1.len(),
        0 <= rids_start <= rids_end <= rids2.len(),
        forall|i: int|
            bools_start <= i < bools_end ==> bools1[i] == bools2[i],
        forall|i: int|
            rids_start <= i < rids_end ==> rids1[i] == rids2[i],
    ensures
        rids_match(
            bools1,
            rids1,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ) <==> rids_match(
            bools2,
            rids2,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_match(
            bools1,
            rids1,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ) == (rids_end == rids_start));
        assert(rids_match(
            bools2,
            rids2,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ) == (rids_end == rids_start));
    } else {
        let b: nat = bools_end - 1;
        assert(bools1[b] == bools2[b]);

        if bools1[b].is_Some() {
            assert(bools2[b].is_Some());
            assert(bools1[b].get_Some_0() == bools2[b].get_Some_0());

            if rids_end > rids_start {
                assert(rids1[rids_end - 1] == rids2[rids_end - 1]);

                rids_match_prefix_congruence(
                    bools1,
                    bools2,
                    rids1,
                    rids2,
                    bools_start,
                    b,
                    rids_start,
                    rids_end - 1,
                );

                assert(rids_match(
                    bools1,
                    rids1,
                    bools_start,
                    bools_end,
                    rids_start,
                    rids_end,
                ) == (
                    rids_end > rids_start
                        && rids1[rids_end - 1] == bools1[b].get_Some_0()
                        && rids_match(
                            bools1,
                            rids1,
                            bools_start,
                            b,
                            rids_start,
                            rids_end - 1,
                        )
                ));

                assert(rids_match(
                    bools2,
                    rids2,
                    bools_start,
                    bools_end,
                    rids_start,
                    rids_end,
                ) == (
                    rids_end > rids_start
                        && rids2[rids_end - 1] == bools2[b].get_Some_0()
                        && rids_match(
                            bools2,
                            rids2,
                            bools_start,
                            b,
                            rids_start,
                            rids_end - 1,
                        )
                ));
            } else {
                assert(rids_end == rids_start);
                assert(!rids_match(
                    bools1,
                    rids1,
                    bools_start,
                    bools_end,
                    rids_start,
                    rids_end,
                ));
                assert(!rids_match(
                    bools2,
                    rids2,
                    bools_start,
                    bools_end,
                    rids_start,
                    rids_end,
                ));
            }
        } else {
            assert(!bools2[b].is_Some());

            rids_match_prefix_congruence(
                bools1,
                bools2,
                rids1,
                rids2,
                bools_start,
                b,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools1,
                rids1,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ) == rids_match(
                bools1,
                rids1,
                bools_start,
                b,
                rids_start,
                rids_end,
            ));

            assert(rids_match(
                bools2,
                rids2,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ) == rids_match(
                bools2,
                rids2,
                bools_start,
                b,
                rids_start,
                rids_end,
            ));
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
    let bools2 = bools.push(Option::Some(rid));
    let rids2 = rids.push(rid);

    assert forall|i: int|
        bools_start <= i < bools_end ==> bools[i] == bools2[i]
    by {
        assert(bools2[i] == bools[i]);
    };

    assert forall|i: int|
        rids_start <= i < rids_end ==> rids[i] == rids2[i]
    by {
        assert(rids2[i] == rids[i]);
    };

    rids_match_prefix_congruence(
        bools,
        bools2,
        rids,
        rids2,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );

    assert(rids_match(
        bools2,
        rids2,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    ));
}


}
