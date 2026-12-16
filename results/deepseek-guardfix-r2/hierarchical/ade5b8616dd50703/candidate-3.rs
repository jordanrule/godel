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

pub proof fn godel_subgoal_0(bools: Seq<Option<ReqId>>, i: nat)
    requires
        i < bools.len(),
    ensures
        bools.push(Option::None)[i as int] == bools[i as int],
{
    assert(bools.push(Option::None).len() == bools.len() + 1);
    assert(bools.push(Option::None)[i as int] == bools[i as int]);
}

pub proof fn godel_subgoal_1(
    b1: Seq<Option<ReqId>>,
    b2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= b1.len(),
        0 <= bools_start <= bools_end <= b2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end),
        forall|i: nat| bools_start <= i < bools_end ==> b1[i] == b2[i],
    ensures
        rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        let last: nat = bools_end - 1;
        assert(bools_start <= last && last < bools_end);
        assert(b1[last] == b2[last]);
        assert forall|i: nat| bools_start <= i < last implies b1[i] == b2[i] by {
            assert(bools_start <= i && i < bools_end);
            assert(b1[i] == b2[i]);
        }
        if b1[last].is_Some() {
            assert(rids_end > rids_start);
            assert(rids_start <= rids_end - 1);
            assert(rids_end - 1 <= rids.len());
            assert(rids[rids_end - 1] == b1[last].get_Some_0());
            assert(rids_match(b1, rids, bools_start, last, rids_start, rids_end - 1));
            godel_subgoal_1(b1, b2, rids, bools_start, last, rids_start, rids_end - 1);
            assert(rids_match(b2, rids, bools_start, last, rids_start, rids_end - 1));
            assert(b2[last].is_Some());
            assert(b2[last].get_Some_0() == b1[last].get_Some_0());
            assert(rids[rids_end - 1] == b2[last].get_Some_0());
            assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(rids_match(b1, rids, bools_start, last, rids_start, rids_end));
            godel_subgoal_1(b1, b2, rids, bools_start, last, rids_start, rids_end);
            assert(rids_match(b2, rids, bools_start, last, rids_start, rids_end));
            assert(!b2[last].is_Some());
            assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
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
