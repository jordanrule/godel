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

proof fn rids_match_agree(
    b1: Seq<Option<ReqId>>,
    b2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bs: nat,
    be: nat,
    rs: nat,
    re: nat,
)
    requires
        0 <= bs <= be <= b1.len(),
        0 <= bs <= be <= b2.len(),
        0 <= rs <= re <= rids.len(),
        forall|i: int| bs <= i < be ==> b1[i] == b2[i],
    ensures
        rids_match(b1, rids, bs, be, rs, re)
            == rids_match(b2, rids, bs, be, rs, re),
    decreases be - bs,
{
    if be == bs {
        assert(rids_match(b1, rids, bs, be, rs, re) == (re == rs));
        assert(rids_match(b2, rids, bs, be, rs, re) == (re == rs));
    } else {
        let idx: nat = (be - 1) as nat;
        assert(bs <= idx < be);
        assert(b1[idx] == b2[idx]);
        assert forall|i: int| bs <= i < idx implies b1[i] == b2[i] by {
            assert(bs <= i < be);
        };
        if b1[idx].is_Some() {
            assert(b2[idx].is_Some());
            assert(b1[idx].get_Some_0() == b2[idx].get_Some_0());
            if re == rs {
                assert(!(re > rs));
                assert(rids_match(b1, rids, bs, be, rs, re) == false);
                assert(rids_match(b2, rids, bs, be, rs, re) == false);
            } else {
                assert(re > rs);
                let re1: nat = (re - 1) as nat;
                assert(0 <= rs <= re1 <= rids.len());
                rids_match_agree(b1, b2, rids, bs, idx, rs, re1);
                assert(rids_match(b1, rids, bs, be, rs, re)
                    == (re > rs
                        && rids[re - 1] == b1[idx].get_Some_0()
                        && rids_match(b1, rids, bs, idx, rs, re1)));
                assert(rids_match(b2, rids, bs, be, rs, re)
                    == (re > rs
                        && rids[re - 1] == b2[idx].get_Some_0()
                        && rids_match(b2, rids, bs, idx, rs, re1)));
            }
        } else {
            assert(!b2[idx].is_Some());
            rids_match_agree(b1, b2, rids, bs, idx, rs, re);
            assert(rids_match(b1, rids, bs, be, rs, re)
                == rids_match(b1, rids, bs, idx, rs, re));
            assert(rids_match(b2, rids, bs, be, rs, re)
                == rids_match(b2, rids, bs, idx, rs, re));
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
    assert forall|i: int| bools_start <= i < bools_end implies
        bools[i] == bools.push(Option::None)[i]
    by {
        assert(bools.push(Option::None)[i] == bools[i]);
    };
    rids_match_agree(
        bools,
        bools.push(Option::None),
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
    assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end)
        == rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end));
    assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
}


}
