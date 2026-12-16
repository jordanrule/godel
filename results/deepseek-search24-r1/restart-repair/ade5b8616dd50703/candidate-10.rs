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
        let last_bools: nat = (bools_end - 1) as nat;

        assert(0 <= bools_start <= last_bools < bools.len());
        assert(last_bools < bools.push(Option::None).len());
        assert(bools.push(Option::None)[last_bools] == bools[last_bools]);

        if bools[last_bools].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last_bools].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last_bools,
                rids_start,
                (rids_end - 1) as nat,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_bools,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_bools,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(bools.push(Option::None)[last_bools].is_Some());
            assert(bools.push(Option::None)[last_bools].get_Some_0()
                == bools[last_bools].get_Some_0());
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
                last_bools,
                rids_start,
                rids_end,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_bools,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_bools,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(Option::None)[last_bools].is_Some());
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
        let last_bools: int = bools_end - 1;

        assert(0 <= bools_start <= last_bools < bools.len());
        assert(last_bools < bools.push(Option::None).len());
        assert(bools.push(Option::None)[last_bools] == bools[last_bools]);

        if bools[last_bools].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last_bools].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last_bools as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_bools as nat,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_bools as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(bools.push(Option::None)[last_bools].is_Some());
            assert(bools.push(Option::None)[last_bools].get_Some_0()
                == bools[last_bools].get_Some_0());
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
                last_bools as nat,
                rids_start,
                rids_end,
            ));

            rids_match_add_none_induction(
                bools,
                rids,
                bools_start,
                last_bools as nat,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last_bools as nat,
                rids_start,
                rids_end,
            ));
            assert(!bools.push(Option::None)[last_bools].is_Some());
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
