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

proof fn godel_subgoal_0<T>(s: Seq<T>, x: T, i: nat)
    requires
        i < s.len(),
    ensures
        s.push(x)[i as int] == s[i as int],
{
    assert(s.push(x).len() == s.len() + 1);
    assert(s.push(x)[i as int] == s[i as int]);
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len() && 0 <= rids_start <= rids_end <= rids.len() && rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let be: nat = (bools_end - 1) as nat;
        assert(bools_end > bools_start);
        assert(bools_start <= be);
        assert(be < bools_end);
        assert(be < bools.len());

        godel_subgoal_0(bools, Option::Some(rid), be);
        assert(bools.push(Option::Some(rid))[be as int] == bools[be as int]);

        if bools[be as int].is_Some() {
            assert(rids_end > rids_start);
            let re: nat = (rids_end - 1) as nat;
            assert(rids_start <= re);
            assert(re < rids.len());

            godel_subgoal_0(rids, rid, re);
            assert(rids.push(rid)[re as int] == rids[re as int]);
            assert(rids[re as int] == bools[be as int].get_Some_0());
            assert(bools.push(Option::Some(rid))[be as int].get_Some_0()
                == bools[be as int].get_Some_0());
            assert(rids.push(rid)[re as int]
                == bools.push(Option::Some(rid))[be as int].get_Some_0());

            assert(rids_match(bools, rids, bools_start, be, rids_start, re));
            assert(be - bools_start < bools_end - bools_start);
            godel_subgoal_1(bools, rids, bools_start, be, rids_start, re, rid);
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                be,
                rids_start,
                re,
            ));
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(!bools[be as int].is_Some());
            assert(!bools.push(Option::Some(rid))[be as int].is_Some());
            assert(rids_match(bools, rids, bools_start, be, rids_start, rids_end));
            assert(be - bools_start < bools_end - bools_start);
            godel_subgoal_1(bools, rids, bools_start, be, rids_start, rids_end, rid);
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                be,
                rids_start,
                rids_end,
            ));
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn lemma_rids_match_push_both(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    godel_subgoal_1(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        rid,
    );
}

pub proof fn rids_match_add_rid(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    lemma_rids_match_push_both(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        rid,
    );
}


}
