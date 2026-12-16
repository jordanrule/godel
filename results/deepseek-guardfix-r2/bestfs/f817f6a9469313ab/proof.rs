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

pub proof fn rids_match_append_irrelevant(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    bools_suffix: Seq<Option<ReqId>>,
    rids_suffix: Seq<ReqId>,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(
            bools + bools_suffix,
            rids + rids_suffix,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
    } else {
        let be: nat = (bools_end - 1) as nat;
        if bools[bools_end - 1].is_Some() {
            let re: nat = (rids_end - 1) as nat;
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[bools_end - 1].get_Some_0());
            assert(rids_match(bools, rids, bools_start, be, rids_start, re));
            rids_match_append_irrelevant(
                bools, rids, bools_start, be, rids_start, re, bools_suffix, rids_suffix,
            );
            assert((bools + bools_suffix)[bools_end - 1] == bools[bools_end - 1]);
            assert((rids + rids_suffix)[rids_end - 1] == rids[rids_end - 1]);
        } else {
            assert(rids_match(bools, rids, bools_start, be, rids_start, rids_end));
            rids_match_append_irrelevant(
                bools, rids, bools_start, be, rids_start, rids_end, bools_suffix, rids_suffix,
            );
            assert((bools + bools_suffix)[bools_end - 1] == bools[bools_end - 1]);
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
    let bools_suffix: Seq<Option<ReqId>> = Seq::new(1, |i: int| Option::Some(rid));
    let rids_suffix: Seq<ReqId> = Seq::new(1, |i: int| rid);
    assert(bools + bools_suffix == bools.push(Option::Some(rid)));
    assert(rids + rids_suffix == rids.push(rid));
    rids_match_append_irrelevant(
        bools, rids, bools_start, bools_end, rids_start, rids_end, bools_suffix, rids_suffix,
    );
}


}
