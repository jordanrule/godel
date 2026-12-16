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
    let b2 = bools.push(Option::Some(rid));
    let r2 = rids.push(rid);

    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(b2.len() == bools.len() + 1);
        assert(r2.len() == rids.len() + 1);
        assert(rids_match(
            b2,
            r2,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools_end > bools_start);
        let be1: nat = (bools_end - 1) as nat;
        assert(bools_start <= be1);
        assert(be1 < bools.len());

        godel_subgoal_0(bools, Option::Some(rid), be1);
        assert(b2[be1 as int] == bools[be1 as int]);

        if bools[be1 as int].is_Some() {
            assert(rids_end > rids_start);
            let re1: nat = (rids_end - 1) as nat;
            assert(rids_start <= re1);
            assert(re1 < rids.len());

            godel_subgoal_0(rids, rid, re1);
            assert(r2[re1 as int] == rids[re1 as int]);
            assert(rids[re1 as int] == bools[be1 as int].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                be1,
                rids_start,
                re1,
            ));

            godel_subgoal_2(
                bools,
                rids,
                bools_start,
                be1,
                rids_start,
                re1,
                rid,
            );

            assert(b2[be1 as int].is_Some());
            assert(r2[re1 as int] == b2[be1 as int].get_Some_0());
            assert(rids_match(
                b2,
                r2,
                bools_start,
                be1,
                rids_start,
                re1,
            ));
            assert(bools_end <= b2.len());
            assert(rids_end <= r2.len());
            assert(rids_match(
                b2,
                r2,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(bools[be1 as int].is_Some() == false);
            assert(rids_match(
                bools,
                rids,
                bools_start,
                be1,
                rids_start,
                rids_end,
            ));

            godel_subgoal_2(
                bools,
                rids,
                bools_start,
                be1,
                rids_start,
                rids_end,
                rid,
            );

            assert(b2[be1 as int].is_Some() == false);
            assert(rids_match(
                b2,
                r2,
                bools_start,
                be1,
                rids_start,
                rids_end,
            ));
            assert(bools_end <= b2.len());
            assert(rids_end <= r2.len());
            assert(rids_match(
                b2,
                r2,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn lemma_rids_match_push_aux(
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
    godel_subgoal_2(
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
    lemma_rids_match_push_aux(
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
