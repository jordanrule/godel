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

proof fn godel_subgoal_0<A>(s: Seq<A>, x: A)
    ensures
        s.push(x) == s + seq![x],
{
    assert forall|i: int|
        0 <= i < s.push(x).len()
        implies s.push(x)[i] == (s + seq![x])[i]
    by {
        if i < s.len() {
        } else {
            assert(i == s.len());
        }
    };
    assert(s.push(x) =~= s + seq![x]);
}

proof fn godel_subgoal_1<A>(s: Seq<A>, extra: Seq<A>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        (s + extra).len() == s.len() + extra.len()
            && (s + extra)[i] == s[i],
{
    assert((s + extra).len() == s.len() + extra.len());
    assert((s + extra)[i] == s[i]);
}

proof fn godel_subgoal_2(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    extra_bools: Seq<Option<ReqId>>,
    extra_rids: Seq<ReqId>,
)
    requires
        0 <= bools_start <= bools_end <= bools.len() && 0 <= rids_start <= rids_end <= rids.len()
            && rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools + extra_bools,
            rids + extra_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools + extra_bools,
            rids + extra_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let i: int = bools_end - 1;
        assert(0 <= i < bools.len());

        if bools[bools_end - 1].is_Some() {
            let j: int = rids_end - 1;
            assert(0 <= j < rids.len());

            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            godel_subgoal_1(bools, extra_bools, i);
            godel_subgoal_1(rids, extra_rids, j);

            assert((bools + extra_bools)[bools_end - 1] == bools[bools_end - 1]);
            assert((rids + extra_rids)[rids_end - 1] == rids[rids_end - 1]);
            assert((bools + extra_bools)[bools_end - 1].is_Some());
            assert((rids + extra_rids)[rids_end - 1]
                == (bools + extra_bools)[bools_end - 1].get_Some_0());

            godel_subgoal_2(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                extra_bools,
                extra_rids,
            );

            assert(rids_match(
                bools + extra_bools,
                rids + extra_rids,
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
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));

            godel_subgoal_1(bools, extra_bools, i);

            assert((bools + extra_bools)[bools_end - 1] == bools[bools_end - 1]);
            assert(!(bools + extra_bools)[bools_end - 1].is_Some());

            godel_subgoal_2(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                extra_bools,
                extra_rids,
            );

            assert(rids_match(
                bools + extra_bools,
                rids + extra_rids,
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

    godel_subgoal_0(bools, Option::Some(rid));
    godel_subgoal_0(rids, rid);
    godel_subgoal_2(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
        seq![Option::Some(rid)],
        seq![rid],
    );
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
