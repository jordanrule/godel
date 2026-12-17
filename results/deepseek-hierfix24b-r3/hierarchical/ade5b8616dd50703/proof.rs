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

pub proof fn godel_subgoal_0<A>(s: Seq<A>, x: A, i: nat)
    requires
        i < s.len(),
    ensures
        s.push(x)[i as int] == s[i as int],
{
    assert(s.push(x)[i as int] == s[i as int]);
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
        forall|i: nat| bools_start <= i < bools_end ==> b1[i as int] == b2[i as int],
    ensures
        rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
            ==> rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
            == (rids_end == rids_start));
        assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
            == (rids_end == rids_start));
    } else {
        let j: nat = (bools_end - 1) as nat;
        assert(bools_start <= j < bools_end);
        assert(b1[j as int] == b2[j as int]);
        assert forall|i: nat| bools_start <= i < j implies b1[i as int] == b2[i as int] by {
            assert(bools_start <= i < bools_end);
        };
        if b1[j as int].is_Some() {
            assert(b2[j as int].is_Some());
            assert(b1[j as int].get_Some_0() == b2[j as int].get_Some_0());
            if rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end) {
                assert(rids_end > rids_start);
                assert(rids[rids_end - 1] == b1[j as int].get_Some_0());
                assert(rids_match(
                    b1, rids, bools_start, j, rids_start, (rids_end - 1) as nat
                ));
                assert(rids_start <= (rids_end - 1) as nat);
                assert((rids_end - 1) as nat <= rids.len());
                godel_subgoal_1(
                    b1, b2, rids, bools_start, j, rids_start, (rids_end - 1) as nat
                );
                assert(rids_match(
                    b2, rids, bools_start, j, rids_start, (rids_end - 1) as nat
                ));
                assert(rids[rids_end - 1] == b2[j as int].get_Some_0());
                assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
            }
        } else {
            assert(!b2[j as int].is_Some());
            if rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end) {
                assert(rids_match(b1, rids, bools_start, j, rids_start, rids_end));
                godel_subgoal_1(b1, b2, rids, bools_start, j, rids_start, rids_end);
                assert(rids_match(b2, rids, bools_start, j, rids_start, rids_end));
                assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
            }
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

    assert forall|i: nat| bools_start <= i < bools_end implies
        bools[i as int] == bools.push(Option::None)[i as int]
    by {
        assert(i < bools.len());
        godel_subgoal_0(bools, Option::None, i);
    };
    assert(bools.push(Option::None).len() >= bools_end);
    godel_subgoal_1(
        bools,
        bools.push(Option::None),
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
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
