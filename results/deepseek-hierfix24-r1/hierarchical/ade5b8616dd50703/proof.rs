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
    bools: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        bools_end <= bools2.len(),
        forall|i: int| bools_start <= i < bools_end ==> #[trigger] bools2[i] == bools[i],
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last: int = bools_end - 1;
        assert(bools_start <= last && last < bools_end);
        assert(bools2[last] == bools[last]);

        if bools[last].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            assert forall|i: int| bools_start <= i < last implies #[trigger] bools2[i] == bools[i] by {
                assert(bools_start <= i < bools_end);
            }

            godel_subgoal_0(
                bools,
                bools2,
                rids,
                bools_start,
                last as nat,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(bools2[last].is_Some());
            assert(bools2[last].get_Some_0() == bools[last].get_Some_0());
            assert(rids_match(
                bools2,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(rids_match(bools, rids, bools_start, last as nat, rids_start, rids_end));

            assert forall|i: int| bools_start <= i < last implies #[trigger] bools2[i] == bools[i] by {
                assert(bools_start <= i < bools_end);
            }

            godel_subgoal_0(
                bools,
                bools2,
                rids,
                bools_start,
                last as nat,
                rids_start,
                rids_end,
            );

            assert(!bools2[last].is_Some());
            assert(rids_match(
                bools2,
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

pub proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    bools_start: nat,
    bools_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
    ensures
        forall|i: int|
            bools_start <= i < bools_end
                ==> #[trigger] bools.push(Option::None)[i] == bools[i],
{
    assert forall|i: int|
        bools_start <= i < bools_end
            implies #[trigger] bools.push(Option::None)[i] == bools[i]
    by {
        assert(0 <= i < bools.len());
        assert(bools.push(Option::None)[i] == bools[i]);
    };
}

proof fn lemma_push_none_prefix_eq(
    bools: Seq<Option<ReqId>>,
    bools_start: nat,
    bools_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
    ensures
        forall|i: int|
            bools_start <= i < bools_end
                ==> #[trigger] bools.push(Option::None)[i] == bools[i],
{
    godel_subgoal_1(bools, bools_start, bools_end);
}

proof fn lemma_rids_match_extend_prefix(
    bools: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        bools_end <= bools2.len(),
        forall|i: int| bools_start <= i < bools_end ==> #[trigger] bools2[i] == bools[i],
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_0(
        bools,
        bools2,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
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
    lemma_push_none_prefix_eq(bools, bools_start, bools_end);
    assert(bools_end <= bools.push(Option::None).len());
    lemma_rids_match_extend_prefix(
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
