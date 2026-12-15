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
    if bools_end == bools_start {
        // Base case: both ranges are empty
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools.spec_index((bools_end - 1) as int);
        if last_bool.is_some() {
            // The last element in bools is Some(rid)
            assert(bools.spec_index((bools_end - 1) as int) === Option::Some(rid));
            assert(rids.spec_index((bools_end - 1) as int) == rid);

            // By the inductive hypothesis, we know that the prefix matches
            rids_match_add_rid(
                bools.drop_last(),
                rids.drop_last(),
                bools_start,
                last_idx,
                rids_start,
                last_idx,
                rid,
            );
            
            // Now check that adding the new element preserves the property
            assert(bools.push(Option::Some(rid)) === bools.drop_last().push(Option::Some(rid)));
            assert(rids.push(rid) === rids.drop_last().push(rid));

            // Use lemma about filter length and seq_contains_after_push
            reveal(rids_match);
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // The last element in bools is None
            // So we're just extending the sequence with another None
            rids_match_add_rid(
                bools.drop_last(),
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
                rid,
            );

            reveal(rids_match);
            assert(rids_match(
                bools.push(Option::Some(rid)),
                rids.push(rid),
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
