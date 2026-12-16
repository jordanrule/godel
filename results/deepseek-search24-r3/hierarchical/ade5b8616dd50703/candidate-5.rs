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

proof fn godel_subgoal_0(s: Seq<Option<ReqId>>, v: Option<ReqId>, i: nat)
    requires
        i < s.len(),
    ensures
        s.push(v)[i as int] == s[i as int],
{
    assert(s.push(v).len() == s.len() + 1);
    assert(s.push(v).drop_last() =~= s);
    assert(s.push(v).drop_last()[i as int] == s[i as int]);
    assert(s.push(v).drop_last()[i as int] == s.push(v)[i as int]);
    assert(s.push(v)[i as int] == s[i as int]);
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    v: Option<ReqId>,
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
        rids_match(bools.push(v), rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(v),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let e: nat = (bools_end - 1) as nat;
        assert(e as int == bools_end - 1);
        assert(bools_start <= e);
        assert(e < bools_end);
        assert(e < bools.len());
        godel_subgoal_0(bools, v, e);
        assert((bools.push(v))[e as int] == bools[e as int]);
        if bools[e as int].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[e as int].get_Some_0());
            let re: nat = (rids_end - 1) as nat;
            assert(re as int == rids_end - 1);
            assert(rids_start <= re);
            assert(re < rids_end);
            assert(re <= rids.len());
            assert(rids_match(bools, rids, bools_start, e, rids_start, re));
            godel_subgoal_1(bools, rids, v, bools_start, e, rids_start, re);
            assert(rids_match(
                bools.push(v),
                rids,
                bools_start,
                e,
                rids_start,
                re,
            ));
            assert((bools.push(v))[e as int].is_Some());
            assert((bools.push(v))[e as int].get_Some_0()
                == bools[e as int].get_Some_0());
            assert(rids[rids_end - 1]
                == (bools.push(v))[e as int].get_Some_0());
            assert(rids_match(
                bools.push(v),
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(rids_match(bools, rids, bools_start, e, rids_start, rids_end));
            godel_subgoal_1(bools, rids, v, bools_start, e, rids_start, rids_end);
            assert(rids_match(
                bools.push(v),
                rids,
                bools_start,
                e,
                rids_start,
                rids_end,
            ));
            assert(!(bools.push(v))[e as int].is_Some());
            assert(rids_match(
                bools.push(v),
                rids,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn lemma_rids_match_push_any(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    v: Option<ReqId>,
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
        rids_match(bools.push(v), rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_1(bools, rids, v, bools_start, bools_end, rids_start, rids_end);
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
    lemma_rids_match_push_any(
        bools,
        rids,
        Option::None,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
