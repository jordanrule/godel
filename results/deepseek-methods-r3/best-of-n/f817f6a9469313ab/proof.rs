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

proof fn rids_match_prefix_extension(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools2: Seq<Option<ReqId>>,
    rids2: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        bools_end <= bools2.len(),
        rids_end <= rids2.len(),
        forall|i: int| 0 <= i < bools_end ==> bools2[i] == bools[i],
        forall|i: int| 0 <= i < rids_end ==> rids2[i] == rids[i],
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools2,
            rids2,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools2[bools_end - 1] == bools[bools_end - 1]);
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
            assert(rids2[rids_end - 1] == rids[rids_end - 1]);

            assert forall|i: int|
                0 <= i < (bools_end - 1) implies bools2[i] == bools[i]
            by {
                assert(0 <= i < bools_end);
            };
            assert forall|i: int|
                0 <= i < (rids_end - 1) implies rids2[i] == rids[i]
            by {
                assert(0 <= i < rids_end);
            };

            rids_match_prefix_extension(
                bools,
                rids,
                bools2,
                rids2,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(bools2[bools_end - 1].is_Some());
            assert(bools2[bools_end - 1].get_Some_0()
                == bools[bools_end - 1].get_Some_0());
            assert(rids2[rids_end - 1]
                == bools2[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools2,
                rids2,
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

            assert forall|i: int|
                0 <= i < (bools_end - 1) implies bools2[i] == bools[i]
            by {
                assert(0 <= i < bools_end);
            };
            assert forall|i: int|
                0 <= i < rids_end implies rids2[i] == rids[i]
            by {
            };

            rids_match_prefix_extension(
                bools,
                rids,
                bools2,
                rids2,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );

            assert(!bools2[bools_end - 1].is_Some());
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
        0 <= i < bools_end
        implies bools.push(Option::Some(rid))[i] == bools[i]
    by {
        assert(i < bools.len());
    };
    assert forall|i: int|
        0 <= i < rids_end
        implies rids.push(rid)[i] == rids[i]
    by {
        assert(i < rids.len());
    };

    rids_match_prefix_extension(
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
