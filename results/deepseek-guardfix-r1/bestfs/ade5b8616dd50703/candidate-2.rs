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

proof fn rids_match_prefix_agree(
    bools1: Seq<Option<ReqId>>,
    bools2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools1.len(),
        0 <= bools_start <= bools_end <= bools2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: nat| bools_start <= i < bools_end ==> bools1[i] == bools2[i],
        rids_match(bools1, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        // both sides reduce to rids_end == rids_start
    } else {
        let last = (bools_end - 1) as nat;
        assert(bools1[last] == bools2[last]);
        if bools1[last].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools1[last].get_Some_0());
            assert(rids[rids_end - 1] == bools2[last].get_Some_0());
            rids_match_prefix_agree(
                bools1,
                bools2,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );
        } else {
            assert(!bools2[last].is_Some());
            rids_match_prefix_agree(
                bools1,
                bools2,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );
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
    let pushed = bools.push(Option::None);
    assert forall|i: nat| bools_start <= i < bools_end implies bools[i] == pushed[i] by {
        assert(pushed[i] == bools[i]);
    }
    assert(bools =~= pushed.take(bools_end));
    rids_match_prefix_agree(
        bools,
        pushed,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
