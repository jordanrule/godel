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

proof fn rids_match_prefix_eq(
    b1: Seq<Option<ReqId>>,
    b2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end,
        bools_end <= b1.len(),
        bools_end <= b2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: int| 0 <= i < bools_end ==> b1[i] == b2[i],
        rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last: int = bools_end - 1;
        assert(0 <= last < bools_end);
        assert(b1[last] == b2[last]);

        if b1[last].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == b1[last].get_Some_0());
            assert(rids_match(
                b1,
                rids,
                bools_start,
                last as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            assert(b2[last].is_Some());
            assert(b2[last].get_Some_0() == b1[last].get_Some_0());
            assert(rids[rids_end - 1] == b2[last].get_Some_0());

            assert forall|i: int| 0 <= i < last implies b1[i] == b2[i] by {
                assert(0 <= i < bools_end);
                assert(b1[i] == b2[i]);
            }

            rids_match_prefix_eq(
                b1,
                b2,
                rids,
                bools_start,
                last as nat,
                rids_start,
                (rids_end - 1) as nat,
            );
        } else {
            assert(!b2[last].is_Some());
            assert(rids_match(
                b1,
                rids,
                bools_start,
                last as nat,
                rids_start,
                rids_end,
            ));

            assert forall|i: int| 0 <= i < last implies b1[i] == b2[i] by {
                assert(0 <= i < bools_end);
                assert(b1[i] == b2[i]);
            }

            rids_match_prefix_eq(
                b1,
                b2,
                rids,
                bools_start,
                last as nat,
                rids_start,
                rids_end,
            );
        }
    }
}

proof fn rids_match_prefix_eq(
    b1: Seq<Option<ReqId>>,
    b2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end,
        bools_end <= b1.len(),
        bools_end <= b2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: int| 0 <= i < bools_end ==> b1[i] == b2[i],
        rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last: nat = (bools_end - 1) as nat;
        assert(b1[last] == b2[last]);

        if b1[last].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == b1[last].get_Some_0());
            assert(rids_match(
                b1,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));

            assert(b2[last].is_Some());
            assert(b2[last].get_Some_0() == b1[last].get_Some_0());
            assert(rids[rids_end - 1] == b2[last].get_Some_0());

            assert forall|i: int| 0 <= i < last implies b1[i] == b2[i] by {
                assert(0 <= i < bools_end);
                assert(b1[i] == b2[i]);
            }

            rids_match_prefix_eq(
                b1,
                b2,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );
        } else {
            assert(!b2[last].is_Some());
            assert(rids_match(
                b1,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            ));

            assert forall|i: int| 0 <= i < last implies b1[i] == b2[i] by {
                assert(0 <= i < bools_end);
                assert(b1[i] == b2[i]);
            }

            rids_match_prefix_eq(
                b1,
                b2,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );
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
    assert forall|i: int| 0 <= i < bools_end implies bools[i] == bools.push(Option::None)[i] by {
        assert(i < bools.len());
        assert(bools.push(Option::None)[i] == bools[i]);
    }

    rids_match_prefix_eq(
        bools,
        bools.push(Option::None),
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
