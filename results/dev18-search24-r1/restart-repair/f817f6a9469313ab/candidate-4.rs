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
    let bools_end_minus_one = (bools_end - 1) as nat;
    let rids_end_minus_one = (rids_end - 1) as nat;

    // Prove bounds for indexing into new_bools and new_rids
    assert(0 <= bools_end_minus_one < bools.len());
    assert(0 <= rids_end_minus_one < rids.len());

    // Prove that the new elements match
    assert(new_bools[bools_end_minus_one as int] === Option::Some(rid));
    assert(new_rids[rids_end_minus_one as int] === rid);

    if matches!(bools[bools_end_minus_one as int], Option::Some(_)) {
        // Case where the last element in bools was Some(rid)
        // Prove the sequence properties we're going to use
        assert(new_bools.take(bools_end as int) =~= bools.take(bools_end as int));
        assert(new_rids.take(rids_end as int) =~= rids.take(rids_end as int));
        assert(new_bools.skip(bools_end as int) =~= bools.skip(bools_end as int));
        assert(new_rids.skip(rids_end as int) =~= rids.skip(rids_end as int));

        // By induction hypothesis
        assert(rids_match(bools, rids, bools_start, bools_end_minus_one, rids_start, rids_end_minus_one));
        assert(rids_match(new_bools, new_rids, bools_start, bools_end_minus_one, rids_start, rids_end_minus_one));

        // The base case of the recursion
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Case where the last element in bools was None
        // Prove the sequence properties we're going to use
        assert(new_bools.take(bools_end as int) =~= bools.take(bools_end as int));
        assert(new_rids.take(rids_end as int) =~= rids.take(rids_end as int));
        assert(new_bools.skip(bools_end as int) =~= bools.skip(bools_end as int));
        assert(new_rids.skip(rids_end as int) =~= rids.skip(rids_end as int));

        // By induction hypothesis
        assert(rids_match(bools, rids, bools_start, bools_end_minus_one, rids_start, rids_end));
        assert(rids_match(new_bools, new_rids, bools_start, bools_end_minus_one, rids_start, rids_end));

        // The base case of the recursion
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    }
}

}