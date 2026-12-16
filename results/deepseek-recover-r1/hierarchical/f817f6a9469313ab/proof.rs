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

proof fn godel_subgoal_0(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_ext: Seq<Option<ReqId>>,
    rids_ext: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        bools_end <= bools_ext.len(),
        rids_end <= rids_ext.len(),
        forall|i: int| 0 <= i < bools_end ==> bools_ext[i] == bools[i],
        forall|i: int| 0 <= i < rids_end ==> rids_ext[i] == rids[i],
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools_ext, rids_ext, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        let be = bools_end - 1;
        let re = rids_end - 1;
        if bools[be].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[re] == bools[be].get_Some_0());
            assert(bools_ext[be] == bools[be]);
            assert(rids_ext[re] == rids[re]);
            assert(bools_ext[be].is_Some());
            assert(rids_ext[re] == bools_ext[be].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                be as nat,
                rids_start,
                re as nat,
            ));
            godel_subgoal_0(
                bools,
                rids,
                bools_ext,
                rids_ext,
                bools_start,
                be as nat,
                rids_start,
                re as nat,
            );
        } else {
            assert(bools_ext[be] == bools[be]);
            assert(!bools_ext[be].is_Some());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                be as nat,
                rids_start,
                rids_end,
            ));
            godel_subgoal_0(
                bools,
                rids,
                bools_ext,
                rids_ext,
                bools_start,
                be as nat,
                rids_start,
                rids_end,
            );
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

    let bools_ext = bools.push(Option::Some(rid));
    let rids_ext = rids.push(rid);

    assert forall|i: int| 0 <= i < bools_end implies bools_ext[i] == bools[i] by {
        assert(i < bools.len());
    };

    assert forall|i: int| 0 <= i < rids_end implies rids_ext[i] == rids[i] by {
        assert(i < rids.len());
    };

    godel_subgoal_0(
        bools,
        rids,
        bools_ext,
        rids_ext,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );

}


}
