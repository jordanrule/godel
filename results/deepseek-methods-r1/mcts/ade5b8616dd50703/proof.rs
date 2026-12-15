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

pub proof fn lemma_rids_match_push_none(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
)
    requires
        0 <= bs <= be <= bools.len(),
        0 <= rs <= re <= rids.len(),
    ensures
        rids_match(bools, rids, bs, be, rs, re) ==> rids_match(
            bools.push(Option::None),
            rids,
            bs,
            be,
            rs,
            re,
        ),
    decreases be - bs,
{
    if be == bs {
        if rids_match(bools, rids, bs, be, rs, re) {
            assert(rids_match(bools.push(Option::None), rids, bs, be, rs, re));
        }
    } else {
        assert(be > bs);
        if rids_match(bools, rids, bs, be, rs, re) {
            if bools[be - 1].is_Some() {
                assert(re > rs);
                assert(rids[re - 1] == bools[be - 1].get_Some_0());
                assert(rids_match(
                    bools,
                    rids,
                    bs,
                    (be - 1) as nat,
                    rs,
                    (re - 1) as nat,
                ));
                lemma_rids_match_push_none(
                    bools,
                    rids,
                    bs,
                    (be - 1) as nat,
                    rs,
                    (re - 1) as nat,
                );
                assert(rids_match(
                    bools.push(Option::None),
                    rids,
                    bs,
                    (be - 1) as nat,
                    rs,
                    (re - 1) as nat,
                ));
                assert((bools.push(Option::None))[be - 1] == bools[be - 1]);
                assert(rids_match(bools.push(Option::None), rids, bs, be, rs, re));
            } else {
                assert(rids_match(
                    bools,
                    rids,
                    bs,
                    (be - 1) as nat,
                    rs,
                    re,
                ));
                lemma_rids_match_push_none(
                    bools,
                    rids,
                    bs,
                    (be - 1) as nat,
                    rs,
                    re,
                );
                assert(rids_match(
                    bools.push(Option::None),
                    rids,
                    bs,
                    (be - 1) as nat,
                    rs,
                    re,
                ));
                assert((bools.push(Option::None))[be - 1] == bools[be - 1]);
                assert(rids_match(bools.push(Option::None), rids, bs, be, rs, re));
            }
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
    lemma_rids_match_push_none(
        bools,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
