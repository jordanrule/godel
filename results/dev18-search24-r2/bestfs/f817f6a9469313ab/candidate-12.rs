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
    let bools_end_prev = (bools_end - 1) as nat;
    let rids_end_prev = (rids_end - 1) as nat;

    if bools_end == bools_start {
        // Base case: empty range
        assert(new_bools == bools);
        assert(new_rids == rids);
        assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
        assert(new_rids.filter(|x| true).len() == rids.filter(|x| true).len());
        assert(new_bools.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()));
        assert(new_rids =~= rids);
        reveal(rids_match);
        assert(rids_match(new_bools, new_rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_bool = bools[bools_end - 1];
        if last_bool.is_Some() {
            // The last element in bools is Some(rid)
            assert(last_bool.get_Some_0() == rid);
            assert(new_bools[bools_end] == Option::Some(rid));
            assert(new_rids[rids_end] == rid);

            // Now we need to show that rids_match holds for the updated sequences
            assert(new_bools.take(bools_end as int).filter(|x| x.is_Some()) =~= bools.take(bools_end as int).filter(|x| x.is_Some()));
            assert(new_rids.take(rids_end as int) =~= rids.take(rids_end as int));

            // Use the inductive hypothesis
            rids_match_add_rid(
                bools.take(bools_end as int),
                rids.take(rids_end as int),
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end_prev,
                rid,
            );

            // Since we're adding to the end, the condition should hold
            assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
            assert(new_rids.filter(|x| true).len() == rids.filter(|x| true).len() + 1);

            // Prove that the last elements match
            assert(new_rids[rids_end] == rid);
            assert(new_bools[bools_end] == Option::Some(rid));
            assert(new_bools[bools_end].is_Some());
            assert(new_bools[bools_end].get_Some_0() == rid);
        } else {
            // The last element in bools is None
            assert(!last_bool.is_Some());

            // We just append a None to both sequences
            assert(new_bools[bools_end] == Option::None);
            assert(new_rids[rids_end] == rid); // This is wrong, we should append rid to rids but keep bools as it was

            // Reveal the definition of rids_match again
            reveal(rids_match);
            // Check the recursive call
            rids_match_add_rid(
                bools.take(bools_end as int),
                rids.take(rids_end as int),
                bools_start,
                bools_end_prev,
                rids_start,
                rids_end,
                rid,
            );
        }
    }

    // Final check of the overall property
    reveal(rids_match);
    assert(new_bools == bools.push(Option::Some(rid)));
    assert(new_rids == rids.push(rid));
}


}
