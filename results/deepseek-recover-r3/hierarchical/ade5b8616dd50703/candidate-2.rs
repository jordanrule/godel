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
    bools1: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        bools_start <= bools_end <= bools1.len(),
        bools_start <= bools_end <= bools2.len(),
        rids_start <= rids_end <= rids.len(),
        forall|i: nat| bools_start <= i < bools_end ==> bools1[i as int] == bools2[i as int],
    ensures
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end)
            <==> rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end)
            == (rids_end == rids_start));
        assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end)
            == (rids_end == rids_start));
    } else {
        let prev: nat = (bools_end - 1) as nat;
        assert(bools_start <= prev < bools_end);
        assert(bools1[prev as int] == bools2[prev as int]);

        if bools1[prev as int].is_Some() {
            assert(bools2[prev as int].is_Some());
            assert(bools1[prev as int].get_Some_0() == bools2[prev as int].get_Some_0());

            if rids_end > rids_start {
                let rprev: nat = (rids_end - 1) as nat;
                assert(rids_start <= rprev <= rids.len());

                assert forall|i: nat| bools_start <= i < prev ==> bools1[i as int] == bools2[i as int] by {
                    assert(bools_start <= i < bools_end);
                    assert(bools1[i as int] == bools2[i as int]);
                }

                godel_subgoal_0(
                    bools1,
                    bools2,
                    rids,
                    bools_start,
                    prev,
                    rids_start,
                    rprev,
                );

                assert(rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end)
                    == (rids_end > rids_start
                        && rids[rids_end - 1] == bools1[prev as int].get_Some_0()
                        && rids_match(bools1, rids, bools_start, prev, rids_start, rprev)));
                assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end)
                    == (rids_end > rids_start
                        && rids[rids_end - 1] == bools2[prev as int].get_Some_0()
                        && rids_match(bools2, rids, bools_start, prev, rids_start, rprev)));
            } else {
                assert(rids_end == rids_start);
                assert(!(rids_end > rids_start));
                assert(rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end)
                    == false);
                assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end)
                    == false);
            }
        } else {
            assert(bools2[prev as int].is_Some() == false);

            assert forall|i: nat| bools_start <= i < prev ==> bools1[i as int] == bools2[i as int] by {
                assert(bools_start <= i < bools_end);
                assert(bools1[i as int] == bools2[i as int]);
            }

            godel_subgoal_0(
                bools1,
                bools2,
                rids,
                bools_start,
                prev,
                rids_start,
                rids_end,
            );

            assert(rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end)
                == rids_match(bools1, rids, bools_start, prev, rids_start, rids_end));
            assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end)
                == rids_match(bools2, rids, bools_start, prev, rids_start, rids_end));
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
}


}
