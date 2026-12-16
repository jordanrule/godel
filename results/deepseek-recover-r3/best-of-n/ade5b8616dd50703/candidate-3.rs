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

proof fn rids_match_agree_on_range(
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
        forall|i: int| bools_start <= i && i < bools_end ==> b1[i] == b2[i],
    ensures
        rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
            <==> rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
            <==> (rids_end == rids_start));
        assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
            <==> (rids_end == rids_start));
    } else {
        let k: nat = bools_end - 1;
        assert(bools_start <= k && k < bools_end);
        assert(b1[k] == b2[k]);
        assert forall|i: int| bools_start <= i && i < k implies b1[i] == b2[i] by {
            assert(bools_start <= i && i < bools_end);
        }
        if b1[k].is_Some() {
            assert(b2[k].is_Some());
            assert(b1[k].get_Some_0() == b2[k].get_Some_0());
            if rids_end > rids_start {
                let re: nat = rids_end - 1;
                rids_match_agree_on_range(
                    b1, b2, rids, bools_start, k, rids_start, re,
                );
                assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
                    <==> (rids_end > rids_start
                        && rids[rids_end - 1] == b1[k].get_Some_0()
                        && rids_match(b1, rids, bools_start, k, rids_start, re)));
                assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
                    <==> (rids_end > rids_start
                        && rids[rids_end - 1] == b2[k].get_Some_0()
                        && rids_match(b2, rids, bools_start, k, rids_start, re)));
            } else {
                assert(rids_end == rids_start);
                assert(!rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end));
                assert(!rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
            }
        } else {
            assert(!b2[k].is_Some());
            rids_match_agree_on_range(
                b1, b2, rids, bools_start, k, rids_start, rids_end,
            );
            assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
                <==> rids_match(b1, rids, bools_start, k, rids_start, rids_end));
            assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
                <==> rids_match(b2, rids, bools_start, k, rids_start, rids_end));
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
        assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
            <==> (rids_end == rids_start));
        assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
            <==> (rids_end == rids_start));
    } else {
        let k: int = bools_end - 1;
        assert(bools_start <= k && k < bools_end);
        assert(b1[k] == b2[k]);
        assert forall|i: int| bools_start <= i && i < k implies b1[i] == b2[i] by {
            assert(bools_start <= i && i < bools_end);
        }
        if b1[k].is_Some() {
            assert(b2[k].is_Some());
            assert(b1[k].get_Some_0() == b2[k].get_Some_0());
            if rids_end > rids_start {
                let re: int = rids_end - 1;
                rids_match_agree_on_range(
                    b1, b2, rids, bools_start, k as nat, rids_start, re as nat,
                );
                assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
                    <==> (rids_end > rids_start
                        && rids[rids_end - 1] == b1[k].get_Some_0()
                        && rids_match(b1, rids, bools_start, k as nat, rids_start, re as nat)));
                assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
                    <==> (rids_end > rids_start
                        && rids[rids_end - 1] == b2[k].get_Some_0()
                        && rids_match(b2, rids, bools_start, k as nat, rids_start, re as nat)));
            } else {
                assert(rids_end == rids_start);
                assert(!rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end));
                assert(!rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end));
            }
        } else {
            assert(!b2[k].is_Some());
            rids_match_agree_on_range(
                b1, b2, rids, bools_start, k as nat, rids_start, rids_end,
            );
            assert(rids_match(b1, rids, bools_start, bools_end, rids_start, rids_end)
                <==> rids_match(b1, rids, bools_start, k as nat, rids_start, rids_end));
            assert(rids_match(b2, rids, bools_start, bools_end, rids_start, rids_end)
                <==> rids_match(b2, rids, bools_start, k as nat, rids_start, rids_end));
        }
    }
}


}
