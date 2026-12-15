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

proof fn rids_match_prefix_irrelevant(
    bools1: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end,
        bools_end <= bools1.len(),
        bools_end <= bools2.len(),
        forall|i: int| 0 <= i && i < bools_end ==> bools1[i] == bools2[i],
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let k: nat = (bools_end - 1) as nat;
        assert(0 <= k && k < bools_end);
        assert(bools1[k] == bools2[k]);

        if bools1[k].is_Some() {
            assert(bools2[k].is_Some());
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools1[k].get_Some_0());
            assert(bools2[k].get_Some_0() == bools1[k].get_Some_0());
            assert(rids_match(
                bools1,
                rids,
                bools_start,
                k,
                rids_start,
                (rids_end - 1) as nat,
            ));

            assert forall|i: int| 0 <= i && i < k implies bools1[i] == bools2[i] by {
                assert(0 <= i && i < bools_end);
                assert(bools1[i] == bools2[i]);
            }

            rids_match_prefix_irrelevant(
                bools1,
                bools2,
                rids,
                bools_start,
                k,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(rids_match(
                bools2,
                rids,
                bools_start,
                k,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(!bools2[k].is_Some());
            assert(rids_match(bools1, rids, bools_start, k, rids_start, rids_end));

            assert forall|i: int| 0 <= i && i < k implies bools1[i] == bools2[i] by {
                assert(0 <= i && i < bools_end);
                assert(bools1[i] == bools2[i]);
            }

            rids_match_prefix_irrelevant(
                bools1,
                bools2,
                rids,
                bools_start,
                k,
                rids_start,
                rids_end,
            );

            assert(rids_match(bools2, rids, bools_start, k, rids_start, rids_end));
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        }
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
if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let k: nat = (bools_end - 1) as nat;
        let ki: int = k as int;
        assert(0 <= ki && ki < bools_end);
        assert(bools1[ki] == bools2[ki]);

        if bools1[ki].is_Some() {
            assert(bools2[ki].is_Some());
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools1[ki].get_Some_0());
            assert(bools2[ki].get_Some_0() == bools1[ki].get_Some_0());
            assert(rids_match(
                bools1,
                rids,
                bools_start,
                k,
                rids_start,
                (rids_end - 1) as nat,
            ));

            assert forall|i: int| 0 <= i && i < ki implies bools1[i] == bools2[i] by {
                assert(0 <= i && i < bools_end);
                assert(bools1[i] == bools2[i]);
            }

            rids_match_prefix_irrelevant(
                bools1,
                bools2,
                rids,
                bools_start,
                k,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(rids_match(
                bools2,
                rids,
                bools_start,
                k,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(!bools2[ki].is_Some());
            assert(rids_match(bools1, rids, bools_start, k, rids_start, rids_end));

            assert forall|i: int| 0 <= i && i < ki implies bools1[i] == bools2[i] by {
                assert(0 <= i && i < bools_end);
                assert(bools1[i] == bools2[i]);
            }

            rids_match_prefix_irrelevant(
                bools1,
                bools2,
                rids,
                bools_start,
                k,
                rids_start,
                rids_end,
            );

            assert(rids_match(bools2, rids, bools_start, k, rids_start, rids_end));
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
