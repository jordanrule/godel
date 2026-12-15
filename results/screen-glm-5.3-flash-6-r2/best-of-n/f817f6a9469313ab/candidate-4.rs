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

proof fn rids_match_push_induction(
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
    assert(b2.len() == bools.len() + 1);
    assert(r2.len() == rids.len() + 1);
    if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        assert(bools_end - 1 < b2.len());
        assert(b2[bools_end - 1] == bools[bools_end - 1]);
        if bools[bools_end - 1].is_Some() {
            assert(rids_end > rids_start);
            assert(rids_end - 1 < r2.len());
            assert(r2[rids_end - 1] == rids[rids_end - 1]);
            rids_match_push_induction(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
        } else {
            assert(rids_end - 1 < r2.len()) by {
                assert(rids_end <= rids.len());
            }
            rids_match_push_induction(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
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
    assert forall|b2: Seq<Option<ReqId>>, r2: Seq<ReqId>|
        0 <= bools_start <= bools_end <= b2.len()
            && 0 <= rids_start <= rids_end <= r2.len()
            && rids_match(b2, r2, bools_start, bools_end, rids_start, rids_end)
        implies rids_match(
            b2.push(Option::Some(rid)),
            r2.push(rid),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ) by {
        proof {
            rids_match_push_induction(
                b2,
                r2,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
                rid,
            );
        }
    }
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