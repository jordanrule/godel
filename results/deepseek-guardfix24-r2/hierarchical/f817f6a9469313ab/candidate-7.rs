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

proof fn godel_subgoal_0<A>(s: Seq<A>, x: A, i: nat)
    requires
        i < s.len(),
    ensures
        s.push(x).len() == s.len() + 1 && s.push(x)[i as int] == s[i as int],
{
    assert(s.push(x).len() == s.len() + 1);
    assert(0 <= i < s.len());
    assert(i < s.push(x).len());
    assert(s.push(x)[i as int] == s[i as int]);
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    rids_start: nat,
    rids_end: nat,
    rid: ReqId,
)
    requires
        0 <= bools_start <= bools.len() && 0 <= rids_start <= rids_end <= rids.len()
            && rids_match(bools, rids, bools_start, bools_start, rids_start, rids_end),
    ensures
        rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_start,
            rids_start,
            rids_end,
        ),
{
    assert(rids_end == rids_start);
    assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
    assert(rids.push(rid).len() == rids.len() + 1);
    assert(rids_match(
        bools.push(Option::Some(rid)),
        rids.push(rid),
        bools_start,
        bools_start,
        rids_start,
        rids_end,
    ));
}

proof fn godel_subgoal_2(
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
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(bools_end <= bools.push(Option::Some(rid)).len());
        assert(rids_end <= rids.push(rid).len());
        assert(rids_match(
            bools.push(Option::Some(rid)),
            rids.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools_end > bools_start);
        assert((bools_end - 1) as nat < bools.len());
        godel_subgoal_0(bools, Option::Some(rid), (bools_end - 1) as nat);
        assert(bools.push(Option::Some(rid))[bools_end - 1]
            == bools[bools_end - 1]);

        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert((rids_end - 1) as nat < rids.len());
            godel_subgoal_0(rids, rid, (rids_end - 1) as nat);
            assert(rids.push(rid)[rids_end - 1] == rids[rids_end - 1]);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            godel_subgoal_2(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            assert(bools.push(Option::Some(rid))[bools_end - 1].is_Some());
            assert(rids.push(rid)[rids_end - 1]
                == bools.push(Option::Some(rid))[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(bools_end <= bools.push(Option::Some(rid)).len());
            assert(rids_end <= rids.push(rid).len());
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(!bools[bools_end - 1].is_Some());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));

            godel_subgoal_2(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );

            assert(!bools.push(Option::Some(rid))[bools_end - 1].is_Some());
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            assert(bools_end <= bools.push(Option::Some(rid)).len());
            assert(rids_end <= rids.push(rid).len());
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
}


}
