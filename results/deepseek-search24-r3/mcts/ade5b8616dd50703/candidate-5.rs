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

proof fn lemma_push_none_prefix(
    bools: Seq<Option<ReqId>>,
    n: nat,
)
    requires
        n <= bools.len(),
    ensures
        forall|i: nat| i < n ==> bools.push(Option::None)[i as int] == bools[i as int],
    decreases n,
{
    if n > 0 {
        lemma_push_none_prefix(bools, (n - 1) as nat);
        assert forall|i: nat| i < n implies bools.push(Option::None)[i as int] == bools[i as int] by {
            if i < n - 1 {
                assert(bools.push(Option::None)[i as int] == bools[i as int]);
            } else {
                assert(i == n - 1);
                assert(bools.push(Option::None)[i as int] == bools[i as int]);
            }
        }
    }
}

proof fn lemma_push_none_prefix(
    bools: Seq<Option<ReqId>>,
    n: nat,
)
    requires
        n <= bools.len(),
    ensures
        forall|i: nat| i < n ==> bools.push(Option::None)[i as int] == bools[i as int],
    decreases n,
{
    if n > 0 {
        lemma_push_none_prefix(bools, (n - 1) as nat);
        assert forall|i: nat| i < n implies bools.push(Option::None)[i as int] == bools[i as int] by {
            if i < n - 1 {
                assert(bools.push(Option::None)[i as int] == bools[i as int]);
            } else {
                assert(i == n - 1);
                assert(bools.push(Option::None)[i as int] == bools[i as int]);
            }
        }
    }
}

proof fn lemma_push_none_prefix(
    bools: Seq<Option<ReqId>>,
    n: nat,
)
    requires
        n <= bools.len(),
    ensures
        forall|i: nat| i < n ==> bools.push(Option::None)[i] == bools[i],
    decreases n,
{
    if n > 0 {
        lemma_push_none_prefix(bools, (n - 1) as nat);
        assert forall|i: nat| i < n implies bools.push(Option::None)[i] == bools[i] by {
            if i < n - 1 {
                assert(bools.push(Option::None)[i] == bools[i]);
            } else {
                assert(i == n - 1);
                assert(bools.push(Option::None)[i] == bools[i]);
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
        let last: nat = (bools_end - 1) as nat;
        lemma_push_none_prefix(bools, bools_end);
        assert(bools.push(Option::None)[last as int] == bools[last as int]);

        if bools[last as int].is_Some() {
            assert(rids_end > rids_start);
            assert(rids[rids_end - 1] == bools[last as int].get_Some_0());
            assert(rids_match(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            );
            assert(rids_match(
                bools.push(Option::None),
                rids,
                bools_start,
                last,
                rids_start,
                (rids_end - 1) as nat,
            ));
            assert(bools.push(Option::None)[last as int].is_Some());
            assert(bools.push(Option::None)[last as int].get_Some_0() == bools[last as int].get_Some_0());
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
                last,
                rids_start,
                rids_end,
            ));
            rids_match_add_none(
                bools,
                rids,
                bools_start,
                last,
                rids_start,
                rids_end,
            );
            assert(!bools.push(Option::None)[last as int].is_Some());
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
