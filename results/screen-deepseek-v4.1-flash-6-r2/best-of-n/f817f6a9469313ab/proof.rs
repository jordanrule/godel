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

proof fn rids_match_congruent(
    bools1: Seq<Option<ReqId>>,
    rids1: Seq<ReqId>,
    bools2: Seq<Option<ReqId>>,
    rids2: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        bools_start <= bools_end <= bools1.len(),
        bools_start <= bools_end <= bools2.len(),
        rids_start <= rids_end <= rids1.len(),
        rids_start <= rids_end <= rids2.len(),
        forall|i: int| bools_start <= i < bools_end ==> bools1[i] == bools2[i],
        forall|i: int| rids_start <= i < rids_end ==> rids1[i] == rids2[i],
        rids_match(bools1, rids1, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        assert(bools_start <= (bools_end - 1) as nat);
        assert(bools1[bools_end - 1] == bools2[bools_end - 1]);

        if bools1[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids1[rids_end - 1] == bools1[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools1,
                rids1,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids1[rids_end - 1] == rids2[rids_end - 1]);

            assert forall|i: int|
                bools_start <= i < (bools_end - 1) as nat
                implies bools1[i] == bools2[i]
            by {
                assert(bools_start <= i < bools_end);
            }

            assert forall|i: int|
                rids_start <= i < (rids_end - 1) as nat
                implies rids1[i] == rids2[i]
            by {
                assert(rids_start <= i < rids_end);
            }

            rids_match_congruent(
                bools1,
                rids1,
                bools2,
                rids2,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(bools2[bools_end - 1].is_Some());
            assert(rids2[rids_end - 1] == bools2[bools_end - 1].get_Some_0());
        } else {
            assert(!bools1[bools_end - 1].is_Some());
            assert(rids_match(
                bools1,
                rids1,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));

            assert forall|i: int|
                bools_start <= i < (bools_end - 1) as nat
                implies bools1[i] == bools2[i]
            by {
                assert(bools_start <= i < bools_end);
            }

            rids_match_congruent(
                bools1,
                rids1,
                bools2,
                rids2,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );

            assert(!bools2[bools_end - 1].is_Some());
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
    assert forall|i: int|
        bools_start <= i < bools_end
        implies bools[i] == bools.push(Option::Some(rid))[i]
    by {
        assert(i < bools.len());
        assert(bools.push(Option::Some(rid))[i] == bools[i]);
    }

    assert forall|i: int|
        rids_start <= i < rids_end
        implies rids[i] == rids.push(rid)[i]
    by {
        assert(i < rids.len());
        assert(rids.push(rid)[i] == rids[i]);
    }

    rids_match_congruent(
        bools,
        rids,
        bools.push(Option::Some(rid)),
        rids.push(rid),
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
