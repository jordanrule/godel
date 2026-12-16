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

proof fn rids_match_prefix_congr(
    a: Seq<Option<ReqId>>,
    b: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= a.len(),
        bools_end <= b.len(),
        0 <= rids_start <= rids_end <= rids.len(),
        forall|i: nat| i < bools_end ==> a[i] == b[i],
        rids_match(a, rids, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(b, rids, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(b, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last: nat = (bools_end - 1) as nat;
        assert(last < bools_end);
        assert(a[last] == b[last]);

        if a[last].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == a[last].get_Some_0());
            assert(rids_match(
                a,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));

            assert forall|i: nat| i < last implies a[i] == b[i] by {
                assert(i < bools_end);
                assert(a[i] == b[i]);
            };

            rids_match_prefix_congr(
                a,
                b,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );

            assert(b[last].is_Some());
            assert(b[last].get_Some_0() == a[last].get_Some_0());
            assert(rids_match(
                b,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(rids_match(b, rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            assert(rids_match(a, rids, bools_start, last, rids_start, rids_end));

            assert forall|i: nat| i < last implies a[i] == b[i] by {
                assert(i < bools_end);
                assert(a[i] == b[i]);
            };

            rids_match_prefix_congr(
                a,
                b,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );

            assert(!b[last].is_Some());
            assert(rids_match(b, rids, bools_start, bools_end, rids_start, rids_end));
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
    assert(bools_end <= bools.push(Option::None).len());

    assert forall|i: nat| i < bools_end implies
        bools[i] == bools.push(Option::None)[i] by
    {
        assert(i < bools.len());
        assert(bools.push(Option::None)[i] == bools[i]);
    };

    rids_match_prefix_congr(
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
