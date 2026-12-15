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
    reveal(rids_match);
    let new_bools = bools.push(Option::Some(rid));
    let new_rids = rids.push(rid);
    let bools_last = bools[bools_end - 1];
    let rids_last = rids[rids_end - 1];

    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
        assert(new_rids.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len());
        assert(new_bools.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()));
        assert(new_rids.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()));
        assert(new_bools =~= bools);
        assert(new_rids =~= rids);
        assert(new_bools.skip(bools_start).take(bools_end - bools_start) =~= bools.skip(bools_start).take(bools_end - bools_start));
        assert(new_rids.skip(rids_start).take(rids_end - rids_start) =~= rids.skip(rids_start).take(rids_end - rids_start));
    } else {
        // Inductive case
        if bools_last.is_Some() {
            // The last element in bools is Some(rid)
            assert(new_bools[bools_end] == Option::Some(rid));
            assert(new_rids[rids_end] == rid);
            assert(new_bools[bools_end - 1] == bools_last);
            assert(new_rids[rids_end - 1] == rids_last);
            assert(new_bools.skip(bools_start).take(bools_end - bools_start) =~= bools.skip(bools_start).take(bools_end - bools_start));
            assert(new_rids.skip(rids_start).take(rids_end - rids_start) =~= rids.skip(rids_start).take(rids_end - rids_start));
            assert(new_rids[rids_end - 1] == new_bools[bools_end - 1].get_Some_0());
            assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
            assert(new_rids.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len() + 1);
            assert(new_bools.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
            assert(new_rids.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()).push(rid));
        } else {
            // The last element in bools is None
            assert(new_bools[bools_end] == Option::Some(rid));
            assert(new_rids[rids_end] == rid);
            assert(new_bools[bools_end - 1] == bools_last);
            assert(new_rids[rids_end - 1] == rids_last);
            assert(new_bools.skip(bools_start).take(bools_end - bools_start) =~= bools.skip(bools_start).take(bools_end - bools_start));
            assert(new_rids.skip(rids_start).take(rids_end - rids_start) =~= rids.skip(rids_start).take(rids_end - rids_start));
            assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
            assert(new_rids.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len());
            assert(new_bools.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()));
            assert(new_rids.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()));
        }
    }

    // Use the lemma that relates length after push
    assert forall|x: Option<ReqId>| #[trigger] new_bools.push(Option::Some(rid).contains(x)) <==> Option::Some(rid) == x || new_bools.contains(x) by {
        vstd::seq_lib::lemma_seq_contains_after_push::<Option<ReqId>>(new_bools, Option::Some(rid), x);
    }
    assert forall|x: ReqId| #[trigger] new_rids.push(rid).contains(x) <==> rid == x || new_rids.contains(x) by {
        vstd::seq_lib::lemma_seq_contains_after_push::<ReqId>(new_rids, rid, x);
    }

    // Establish extensional equality of filtered sequences
    assert(new_bools.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
    assert(new_rids.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()).push(rid));

    // Verify that the property holds for the new sequences
    reveal(rids_match);
}

}