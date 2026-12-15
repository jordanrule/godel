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

proof fn rids_match_add_none_induction(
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
    decreases bools_end - bools_start,
{
    assert forall|i: nat| i < bools.len() implies bools.push(Option::None)[i] == bools[i] by {
    };
    assert(bools.push(Option::None).len() == bools.len() + 1);

    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let last_idx: nat = (bools_end - 1) as nat;
        assert(bools.push(Option::None)[last_idx] == bools[last_idx]);

        if bools[last_idx].is_Some() {
            let last_rid: nat = (rids_end - 1) as nat;
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                last_rid,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                last_rid,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_idx,
                rids_start,
                last_rid,
            ));
            assert(bools.push(Option::None)[last_idx].is_Some());
            assert(rids[rids_end - 1] == bools.push(Option::None)[last_idx].get_Some_0());
            assert(rids_match(
                bools.push(Option::None),
                rids,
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
                last_idx,
                rids_start,
                rids_end,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(Option::None)[last_idx].is_Some());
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
assert forall|i: int| 0 <= i && i < bools.len() as int implies bools.push(Option::None)[i] == bools[i] by {
    };
    assert(bools.push(Option::None).len() == bools.len() + 1);

    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let last_idx: int = bools_end - 1;
        assert(0 <= last_idx && last_idx < bools.len() as int);
        assert(bools.push(Option::None)[last_idx] == bools[last_idx]);

        if bools[last_idx].is_Some() {
            let last_rid: nat = (rids_end - 1) as nat;
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last_idx].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last_idx as nat,
                rids_start,
                last_rid,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_idx as nat,
                rids_start,
                last_rid,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_idx as nat,
                rids_start,
                last_rid,
            ));
            assert(bools.push(Option::None)[last_idx].is_Some());
            assert(rids[rids_end - 1] == bools.push(Option::None)[last_idx].get_Some_0());
            assert(rids_match(
                bools.push(Option::None),
                rids,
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
                last_idx as nat,
                rids_start,
                rids_end,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_idx as nat,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_idx as nat,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(Option::None)[last_idx].is_Some());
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
}


}
