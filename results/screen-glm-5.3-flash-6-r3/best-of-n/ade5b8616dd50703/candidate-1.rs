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

proof fn lemma_add_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end2: nat,
    rids_start: nat,
    rids_end2: nat,
)
    requires
        0 <= bools_start <= bools_end2 <= bools.len(),
        0 <= rids_start <= rids_end2 <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end2, rids_start, rids_end2),
    ensures
        rids_match(bools.push(Option::None), rids, bools_start, bools_end2, rids_start, rids_end2),
    decreases bools_end2 - bools_start,
{
    let pushed = bools.push(Option::None);
    if bools_end2 == bools_start {
        assert(rids_match(pushed, rids, bools_start, bools_end2, rids_start, rids_end2));
    } else {
        assert(pushed.len() == bools.len() + 1);
        assert(bools_end2 - 1 < pushed.len());
        assert(pushed[bools_end2 - 1] == bools[bools_end2 - 1]);
        if bools[bools_end2 - 1].is_Some() {
            assert(rids_end2 > rids_start);
            assert(rids[rids_end2 - 1] == pushed[bools_end2 - 1].get_Some_0());
            assert(rids_match(
                pushed,
                rids,
                bools_start,
                (bools_end2 - 1) as nat,
                rids_start,
                (rids_end2 - 1) as nat,
            )) by {
                lemma_add_none(
                    bools,
                    rids,
                    bools_start,
                    (bools_end2 - 1) as nat,
                    rids_start,
                    (rids_end2 - 1) as nat,
                );
            }
            assert(rids_match(pushed, rids, bools_start, bools_end2, rids_start, rids_end2));
        } else {
            assert(rids_match(
                pushed,
                rids,
                bools_start,
                (bools_end2 - 1) as nat,
                rids_start,
                rids_end2,
            )) by {
                lemma_add_none(
                    bools,
                    rids,
                    bools_start,
                    (bools_end2 - 1) as nat,
                    rids_start,
                    rids_end2,
                );
            }
            assert(rids_match(pushed, rids, bools_start, bools_end2, rids_start, rids_end2));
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
    lemma_add_none(bools, rids, bools_start, bools_end, rids_start, rids_end);
}

}