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
    reveal(rids_match);
    let bools_new = bools.push(Option::None);
    assert(bools_new.len() == bools.len() + 1);
    
    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    let last_idx = (bools_end - 1) as nat;
    let last_elem = bools.spec_index((bools_end - 1) as int);
    
    if matches!(last_elem, Option::Some(_)) {
        // The last element in bools is Some(id)
        assert(bools_new.spec_index((bools_end - 1) as int) === bools.spec_index((bools_end - 1) as int));
        assert(matches!(bools_new.spec_index((bools_end - 1) as int), Option::Some(_)));
        
        let id = last_elem.get_Some_0();
        assert(bools_new.spec_index((bools_end - 1) as int).get_Some_0() === id);

        // By induction hypothesis:
        rids_match_add_none(
            bools,
            rids,
            bools_start,
            last_idx,
            rids_start,
            (rids_end - 1) as nat,
        );
        
        // Now we must show that rids_match holds for the new sequence
        assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, (rids_end - 1) as nat));
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element in bools is None
        assert(bools_new.spec_index((bools_end - 1) as int) === bools.spec_index((bools_end - 1) as int));
        assert(!matches!(bools_new.spec_index((bools_end - 1) as int), Option::Some(_)));
        
        // By induction hypothesis:
        rids_match_add_none(
            bools,
            rids,
            bools_start,
            last_idx,
            rids_start,
            rids_end,
        );
        
        // Since the last element is None, it does not contribute to matching rids
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    }
}


}
