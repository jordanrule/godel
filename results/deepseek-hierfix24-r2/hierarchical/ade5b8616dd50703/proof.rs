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
    bools_a: Seq<Option<ReqId>>,
    bools_b: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools_a.len(),
        bools_end <= bools_b.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: nat| bools_start <= i && i < bools_end ==> bools_a[i as int] == bools_b[i as int],
        rids_match(bools_a, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools_b, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_start == bools_end {
        assert(rids_end == rids_start);
        assert(rids_match(bools_b, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last: nat = (bools_end - 1) as nat;
        assert(bools_start <= last);
        assert(last < bools_end);
        assert(last < bools_a.len());
        assert(last < bools_b.len());
        assert(bools_a[last as int] == bools_b[last as int]);
        assert forall|i: nat| bools_start <= i && i < last implies bools_a[i as int] == bools_b[i as int] by {
            assert(i < bools_end);
        };
        if bools_a[last as int].is_Some() {
            assert(bools_b[last as int].is_Some());
            assert(rids_end > rids_start);
            assert(rids[(rids_end - 1) as int] == bools_a[last as int].get_Some_0());
            assert(rids[(rids_end - 1) as int] == bools_b[last as int].get_Some_0());
            assert(rids_match(
                bools_a,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids_start <= (rids_end - 1) as nat);
            assert((rids_end - 1) as nat <= rids.len());
            godel_subgoal_0(
                bools_a,
                bools_b,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );
            assert(rids_match(
                bools_b,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids_match(bools_b, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(!bools_b[last as int].is_Some());
            assert(rids_match(bools_a, rids, bools_start, last, rids_start, rids_end));
            godel_subgoal_0(
                bools_a,
                bools_b,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );
            assert(rids_match(bools_b, rids, bools_start, last, rids_start, rids_end));
            assert(rids_match(bools_b, rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

pub proof fn godel_subgoal_1(bools: Seq<Option<ReqId>>, i: nat)
    requires
        i < bools.len(),
    ensures
        bools.push(Option::None).len() == bools.len() + 1,
        bools.push(Option::None)[i as int] == bools[i as int],
{
    assert(bools.push(Option::None).len() == bools.len() + 1);
    assert(bools.push(Option::None)[i as int] == bools[i as int]);
}

proof fn seq_push_none_eq_before_len(
    bools: Seq<Option<ReqId>>,
    i: nat,
)
    requires
        i < bools.len(),
    ensures
        bools[i as int] == bools.push(Option::None)[i as int],
{
    godel_subgoal_1(bools, i);
    assert(bools[i as int] == bools.push(Option::None)[i as int]);
}

proof fn rids_match_congruent_on_range(
    bools_a: Seq<Option<ReqId>>,
    bools_b: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools_a.len(),
        bools_end <= bools_b.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: nat| bools_start <= i && i < bools_end ==> bools_a[i as int] == bools_b[i as int],
        rids_match(bools_a, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools_b, rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_0(
        bools_a,
        bools_b,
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
    assert(bools_end <= bools.push(Option::None).len());
    assert forall|i: nat| bools_start <= i && i < bools_end implies
        bools[i as int] == bools.push(Option::None)[i as int]
    by {
        assert(i < bools.len());
        seq_push_none_eq_before_len(bools, i);
    };
    rids_match_congruent_on_range(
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
