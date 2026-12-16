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

proof fn godel_subgoal_0(bools: Seq<Option<ReqId>>, i: nat)
    requires
        i < bools.len(),
    ensures
        bools.push(Option::None)[i as int] == bools[i as int],
{
    assert(bools.push(Option::None).len() == bools.len() + 1);
    assert(bools.push(Option::None)[i as int] == bools[i as int]);
}

proof fn godel_subgoal_1(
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
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let last: nat = (bools_end - 1) as nat;
        godel_subgoal_0(bools, last);
        assert(bools.push(Option::None)[last as int] == bools[last as int]);

        if bools[last as int].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last as int].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));

            godel_subgoal_1(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(bools.push(Option::None)[last as int].is_Some());
            assert(rids[rids_end - 1]
                == bools.push(Option::None)[last as int].get_Some_0());
            assert(rids_match(
                bools.push(Option::None),
                rids,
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
                last,
                rids_start,
                rids_end,
            ));

            godel_subgoal_1(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );

            assert(!bools.push(Option::None)[last as int].is_Some());
            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn lemma_push_none_index(bools: Seq<Option<ReqId>>, i: nat)
    requires
        i < bools.len(),
    ensures
        bools.push(Option::None)[i as int] == bools[i as int],
{
    godel_subgoal_0(bools, i);
}

proof fn lemma_rids_match_push_none_aux(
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
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let last: nat = (bools_end - 1) as nat;
        lemma_push_none_index(bools, last);
        assert(bools.push(Option::None)[last as int] == bools[last as int]);

        if bools[last as int].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last as int].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));

            lemma_rids_match_push_none_aux(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(bools.push(Option::None)[last as int].is_Some());
            assert(rids[rids_end - 1]
                == bools.push(Option::None)[last as int].get_Some_0());
            assert(rids_match(
                bools.push(Option::None),
                rids,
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
                last,
                rids_start,
                rids_end,
            ));

            lemma_rids_match_push_none_aux(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );

            assert(!bools.push(Option::None)[last as int].is_Some());
            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                bools_end,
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
    lemma_rids_match_push_none_aux(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
