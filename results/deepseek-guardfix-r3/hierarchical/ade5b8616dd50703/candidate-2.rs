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

pub proof fn godel_subgoal_0(
    a: Seq<Option<ReqId>>,
    b: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= a.len(),
        bools_end <= b.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: int| 0 <= i < bools_end ==> a[i] == b[i],
    ensures
        rids_match(a, rids, bools_start, bools_end, rids_start, rids_end)
            <==> rids_match(b, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_match(a, rids, bools_start, bools_end, rids_start, rids_end)
            <==> rids_end == rids_start);
        assert(rids_match(b, rids, bools_start, bools_end, rids_start, rids_end)
            <==> rids_end == rids_start);
    } else {
        let idx: int = bools_end - 1;
        assert(0 <= idx < bools_end);
        assert(a[idx] == b[idx]);

        assert forall|i: int| 0 <= i < bools_end - 1 ==> a[i] == b[i] by {
            assert(0 <= i < bools_end);
            assert(a[i] == b[i]);
        };

        if a[idx].is_Some() {
            assert(b[idx].is_Some());
            assert(a[idx].get_Some_0() == b[idx].get_Some_0());

            if rids_end > rids_start {
                godel_subgoal_0(
                    a,
                    b,
                    rids,
                    bools_start,
                    (bools_end - 1) as nat,
                    rids_start,
                    (rids_end - 1) as nat,
                );

                assert(rids_match(a, rids, bools_start, bools_end, rids_start, rids_end)
                    <==> (rids[rids_end - 1] == a[idx].get_Some_0()
                        && rids_match(
                            a,
                            rids,
                            bools_start,
                            (bools_end - 1) as nat,
                            rids_start,
                            (rids_end - 1) as nat,
                        )));
                assert(rids_match(b, rids, bools_start, bools_end, rids_start, rids_end)
                    <==> (rids[rids_end - 1] == b[idx].get_Some_0()
                        && rids_match(
                            b,
                            rids,
                            bools_start,
                            (bools_end - 1) as nat,
                            rids_start,
                            (rids_end - 1) as nat,
                        )));
            } else {
                assert(rids_end == rids_start);
                assert(!rids_match(a, rids, bools_start, bools_end, rids_start, rids_end));
                assert(!rids_match(b, rids, bools_start, bools_end, rids_start, rids_end));
            }
        } else {
            assert(!b[idx].is_Some());

            godel_subgoal_0(
                a,
                b,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            );

            assert(rids_match(a, rids, bools_start, bools_end, rids_start, rids_end)
                <==> rids_match(
                    a,
                    rids,
                    bools_start,
                    (bools_end - 1) as nat,
                    rids_start,
                    rids_end,
                ));
            assert(rids_match(b, rids, bools_start, bools_end, rids_start, rids_end)
                <==> rids_match(
                    b,
                    rids,
                    bools_start,
                    (bools_end - 1) as nat,
                    rids_start,
                    rids_end,
                ));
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
