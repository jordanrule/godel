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
    
    // Case analysis on whether the last element of bools is Some(rid)
    if bools.spec_index((bools_end as int) - 1).is_Some() {
        // The last element in bools was Some(_), so we check if it matches the rid being added
        assert(new_bools.spec_index((bools_end as int) - 1) == bools.spec_index((bools_end as int) - 1));
        assert(new_rids.spec_index((rids_end as int) - 1) == rids.spec_index((rids_end as int) - 1));
        assert(new_bools.spec_index(bools_end as int) == Option::Some(rid));
        assert(new_rids.spec_index(rids_end as int) == rid);
        
        // Since the last element was Some(rid), we know that rids[rids_end - 1] == rid
        assert(rids.spec_index((rids_end as int) - 1) == rid);
        assert(new_rids.spec_index(rids_end as int) == rid);
        assert(new_rids.spec_index((rids_end as int) - 1) == rids.spec_index((rids_end as int) - 1));

        // Now show that the prefix of bools and rids match correctly after removing the last element
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));
        
        // By induction hypothesis, the prefix still matches
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
        ));

        // We now verify that both sequences match up to the new end
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        // The last element in bools was None, so adding a new Some(rid) does not affect the matching logic
        assert(new_bools.spec_index((bools_end as int) - 1) == bools.spec_index((bools_end as int) - 1));
        assert(new_bools.spec_index(bools_end as int) == Option::Some(rid));
        assert(new_rids.spec_index(rids_end as int) == rid);

        // The prefix remains unchanged in terms of matching behavior
        assert(rids_match(
            bools,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));

        // Inductively apply the property for the prefix
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
        ));
        
        // Show that the full sequences match up to the new end
        assert(rids_match(
            new_bools,
            new_rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    }
}


}
