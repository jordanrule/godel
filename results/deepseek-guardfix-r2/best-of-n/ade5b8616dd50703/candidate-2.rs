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

proof fn rids_match_add_none_induct(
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
        let i: nat = bools_end - 1;
        assert(bools_end > bools_start);
        assert(bools_start <= i < bools_end);
        assert(i < bools.len());
        assert(bools.push(Option::None)[i] == bools[i]);

        if bools[i].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[i].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                i,
                rids_start,
                rids_end - 1,
            ));

            rids_match_add_none_induct(
                bools,
                rids,
                bools_start,
                i,
                rids_start,
                rids_end - 1,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                i,
                rids_start,
                rids_end - 1,
            ));
            assert(bools.push(Option::None)[i].is_Some());
            assert(bools.push(Option::None)[i].get_Some_0() == bools[i].get_Some_0());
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
                i,
                rids_start,
                rids_end,
            ));

            rids_match_add_none_induct(
                bools,
                rids,
                bools_start,
                i,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                i,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(Option::None)[i].is_Some());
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
proof fn rids_match_add_none_induct(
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
        let i: int = bools_end - 1;
        let j: nat = (bools_end - 1) as nat;
        assert(bools_end > bools_start);
        assert(bools_start <= i < bools_end);
        assert(i < bools.len());
        assert(j < bools.len());
        assert(bools.push(Option::None)[i] == bools[i]);

        if bools[i].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[i].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                j,
                rids_start,
                (rids_end - 1) as nat,
            ));

            rids_match_add_none_induct(
                bools,
                rids,
                bools_start,
                j,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                j,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(bools.push(Option::None)[i].is_Some());
            assert(bools.push(Option::None)[i].get_Some_0() == bools[i].get_Some_0());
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
                j,
                rids_start,
                rids_end,
            ));

            rids_match_add_none_induct(
                bools,
                rids,
                bools_start,
                j,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                j,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(Option::None)[i].is_Some());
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


}
