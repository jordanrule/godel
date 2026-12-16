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

proof fn rids_match_add_rid_induct(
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
    let new_bools = bools.push(Option::Some(rid));
    let new_rids = rids.push(rid);

    assert(new_bools.len() == bools.len() + 1);
    assert(new_rids.len() == rids.len() + 1);

    assert forall|i: int| 0 <= i < bools.len() implies new_bools[i] == bools[i] by {
        assert(new_bools[i] == bools[i]);
    }
    assert forall|j: int| 0 <= j < rids.len() implies new_rids[j] == rids[j] by {
        assert(new_rids[j] == rids[j]);
    }

    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        assert(bools_end > bools_start);

        if bools[bools_end - 1].is_Some() {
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

            rids_match_add_rid_induct(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            assert(new_bools[bools_end - 1] == bools[bools_end - 1]);
            assert(new_rids[rids_end - 1] == rids[rids_end - 1]);
            assert(new_bools[bools_end - 1].is_Some());
            assert(new_rids[rids_end - 1] == new_bools[bools_end - 1].get_Some_0());
            assert(rids_match(
                new_bools,
                new_rids,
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

            rids_match_add_rid_induct(
                bools,
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );

            assert(new_bools[bools_end - 1] == bools[bools_end - 1]);
            assert(!new_bools[bools_end - 1].is_Some());
            assert(rids_match(
                new_bools,
                new_rids,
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
    rids_match_add_rid_induct(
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
