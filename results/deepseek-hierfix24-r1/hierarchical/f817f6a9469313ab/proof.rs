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
    bools1: Seq<Option<ReqId>>,
    rids1: Seq<ReqId>,
    bools2: Seq<Option<ReqId>>,
    rids2: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools1.len(),
        0 <= rids_start <= rids_end <= rids1.len(),
        bools_end <= bools2.len(),
        rids_end <= rids2.len(),
        forall|i: int| 0 <= i < bools_end ==> bools2[i] == bools1[i],
        forall|i: int| 0 <= i < rids_end ==> rids2[i] == rids1[i],
        rids_match(bools1, rids1, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end),
    decreases bools_end - bools_start,
{
    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(rids_match(
            bools2,
            rids2,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        let bi: int = bools_end - 1;
        assert(0 <= bi < bools_end);
        assert(bools2[bi] == bools1[bi]);

        if bools1[bi].is_Some() {
            assert(rids_end > rids_start);
            assert(rids1[rids_end - 1] == bools1[bi].get_Some_0());
            assert(rids_match(
                bools1,
                rids1,
                bools_start,
                bi as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            let ri: int = rids_end - 1;
            assert(0 <= ri < rids_end);
            assert(rids2[ri] == rids1[ri]);

            assert forall|i: int| 0 <= i < bi implies bools2[i] == bools1[i] by {
                assert(0 <= i < bools_end);
                assert(bools2[i] == bools1[i]);
            };
            assert forall|i: int| 0 <= i < ri implies rids2[i] == rids1[i] by {
                assert(0 <= i < rids_end);
                assert(rids2[i] == rids1[i]);
            };

            godel_subgoal_0(
                bools1,
                rids1,
                bools2,
                rids2,
                bools_start,
                bi as nat,
                rids_start,
                ri as nat,
            );

            assert(rids_match(
                bools2,
                rids2,
                bools_start,
                bi as nat,
                rids_start,
                ri as nat,
            ));
            assert(rids2[rids_end - 1] == bools2[bi].get_Some_0());
            assert(rids_match(
                bools2,
                rids2,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            assert(rids_match(
                bools1,
                rids1,
                bools_start,
                bi as nat,
                rids_start,
                rids_end,
            ));

            assert forall|i: int| 0 <= i < bi implies bools2[i] == bools1[i] by {
                assert(0 <= i < bools_end);
                assert(bools2[i] == bools1[i]);
            };
            assert forall|i: int| 0 <= i < rids_end implies rids2[i] == rids1[i] by {
                assert(rids2[i] == rids1[i]);
            };

            godel_subgoal_0(
                bools1,
                rids1,
                bools2,
                rids2,
                bools_start,
                bi as nat,
                rids_start,
                rids_end,
            );

            assert(rids_match(
                bools2,
                rids2,
                bools_start,
                bi as nat,
                rids_start,
                rids_end,
            ));
            assert(!bools2[bi].is_Some());
            assert(rids_match(
                bools2,
                rids2,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}

proof fn godel_subgoal_1<A>(s: Seq<A>, x: A, n: nat)
    requires
        n <= s.len(),
    ensures
        forall|i: int| 0 <= i < n ==> s.push(x)[i] == s[i],
{
    assert forall|i: int| 0 <= i < n implies s.push(x)[i] == s[i] by {
        assert(0 <= i < s.len());
    };
}

proof fn lemma_seq_push_prefix_eq<A>(s: Seq<A>, x: A, n: nat)
    requires
        n <= s.len(),
    ensures
        forall|i: int| 0 <= i < n ==> s.push(x)[i] == s[i],
{
    assert forall|i: int| 0 <= i < n implies s.push(x)[i] == s[i] by {
        assert(0 <= i < s.len());
    };
}

proof fn rids_match_prefix_extension(
    bools1: Seq<Option<ReqId>>,
    rids1: Seq<ReqId>,
    bools2: Seq<Option<ReqId>>,
    rids2: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
)
    requires
        0 <= bools_start <= bools_end <= bools1.len(),
        0 <= rids_start <= rids_end <= rids1.len(),
        bools_end <= bools2.len(),
        rids_end <= rids2.len(),
        forall|i: int| 0 <= i < bools_end ==> bools2[i] == bools1[i],
        forall|i: int| 0 <= i < rids_end ==> rids2[i] == rids1[i],
        rids_match(bools1, rids1, bools_start, bools_end, rids_start, rids_end),
    ensures
        rids_match(bools2, rids2, bools_start, bools_end, rids_start, rids_end),
{
    godel_subgoal_0(
        bools1,
        rids1,
        bools2,
        rids2,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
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
    lemma_seq_push_prefix_eq(bools, Option::Some(rid), bools_end);
    lemma_seq_push_prefix_eq(rids, rid, rids_end);
    rids_match_prefix_extension(
        bools,
        rids,
        bools.push(Option::Some(rid)),
        rids.push(rid),
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    );
}


}
