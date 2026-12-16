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

proof fn godel_subgoal_0(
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
        rids_match(b1, rids, bs, be, rs, re),
        forall|i: int| bs <= i < be ==> b1[i] == b2[i],
    ensures
        rids_match(b2, rids, bs, be, rs, re),
    decreases be - bs,
{
    if be == bs {
        assert(re == rs);
        assert(rids_match(b2, rids, bs, be, rs, re));
    } else {
        assert(be > bs);
        assert(be > 0);
        assert(bs <= be - 1);
        assert(be - 1 < be);
        assert(b1[be - 1] == b2[be - 1]);

        if b1[be - 1].is_Some() {
            assert(b2[be - 1].is_Some());
            assert(re > rs);
            assert(rids[re - 1] == b1[be - 1].get_Some_0());
            assert(rids_match(
                b1,
                rids,
                bs,
                (be - 1) as nat,
                rs,
                (re - 1) as nat,
            ));

            assert(0 <= rs <= re - 1 <= rids.len());
            assert(0 <= bs <= be - 1 <= b1.len());
            assert(0 <= bs <= be - 1 <= b2.len());

            assert forall|i: int| bs <= i < be - 1 implies b1[i] == b2[i] by {
                assert(bs <= i && i < be);
                assert(b1[i] == b2[i]);
            }

            godel_subgoal_0(
                b1,
                b2,
                rids,
                bs,
                (be - 1) as nat,
                rs,
                (re - 1) as nat,
            );

            assert(rids_match(
                b2,
                rids,
                bs,
                (be - 1) as nat,
                rs,
                (re - 1) as nat,
            ));
            assert(rids[re - 1] == b2[be - 1].get_Some_0());
            assert(rids_match(b2, rids, bs, be, rs, re));
        } else {
            assert(!b2[be - 1].is_Some());
            assert(rids_match(b1, rids, bs, (be - 1) as nat, rs, re));

            assert(0 <= rs <= re <= rids.len());
            assert(0 <= bs <= be - 1 <= b1.len());
            assert(0 <= bs <= be - 1 <= b2.len());

            assert forall|i: int| bs <= i < be - 1 implies b1[i] == b2[i] by {
                assert(bs <= i && i < be);
                assert(b1[i] == b2[i]);
            }

            godel_subgoal_0(b1, b2, rids, bs, (be - 1) as nat, rs, re);

            assert(rids_match(b2, rids, bs, (be - 1) as nat, rs, re));
            assert(rids_match(b2, rids, bs, be, rs, re));
        }
    }
}

proof fn godel_subgoal_1(bools: Seq<Option<ReqId>>, bs: nat, be: nat)
    requires
        0 <= bs <= be <= bools.len(),
    ensures
        forall|i: int| bs <= i < be ==> bools.push(Option::None)[i] == bools[i],
        be <= bools.push(Option::None).len(),
{
    assert(bools.push(Option::None).len() == bools.len() + 1);
    assert(be <= bools.push(Option::None).len());

    assert forall|i: int| bs <= i < be implies bools.push(Option::None)[i] == bools[i] by {
        assert(0 <= i < bools.len());
        assert(bools.push(Option::None)[i] == bools[i]);
    }
}

proof fn lemma_push_none_preserves_prefix(
    bools: Seq<Option<ReqId>>,
    bools_start: nat,
    bools_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools.len(),
    ensures
        forall|i: int| bools_start <= i < bools_end ==> bools.push(Option::None)[i] == bools[i],
        bools_end <= bools.push(Option::None).len(),
{
    godel_subgoal_1(bools, bools_start, bools_end);
}

proof fn lemma_rids_match_bool_prefix_congr(
    b1: Seq<Option<ReqId>>,
    b2: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= b1.len(),
        0 <= bools_start <= bools_end <= b2.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end),
        forall|i: int| bools_start <= i < bools_end ==> b1[i] == b2[i],
    ensures
        rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_0(
        b1,
        b2,
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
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
    lemma_push_none_preserves_prefix(bools, bools_start, bools_end);
    lemma_rids_match_bool_prefix_congr(
        bools,
        bools.push(Option::None),
        rids,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
