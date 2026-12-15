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
        assert(rids_end == rids_start);
        assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Inductive case: non-empty range
        let last_idx = (bools_end - 1) as nat;
        let last_bool = bools[last_idx];
        
        // Helper to handle the case where last_bool is Some
        proof fn handle_some_case(
            bools: Seq<Option<ReqId>>,
            rids: Seq<ReqId>,
            bools_start: nat,
            bools_end: nat,
            rids_start: nat,
            rids_end: nat,
            last_idx: nat,
            last_bool: Option<ReqId>,
        ) {
            if last_bool.is_Some() {
                let last_rid = last_bool.get_Some_0();
                assert(rids[rids_end - 1] == last_rid);
                assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end - 1));
                
                let bools_new = bools.push(Option::None);
                assert(bools_new[last_idx] == last_bool);
                assert(bools_new.contains(last_bool) <==> bools.contains(last_bool));
                assert(bools_new.contains(Option::None) <==> true);
                assert(bools_new.take(bools_end) == bools.take(bools_end));
                assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end - 1));
                assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
            }
        }

        // Helper to handle the case where last_bool is None
        proof fn handle_none_case(
            bools: Seq<Option<ReqId>>,
            rids: Seq<ReqId>,
            bools_start: nat,
            bools_end: nat,
            rids_start: nat,
            rids_end: nat,
            last_idx: nat,
        ) {
            assert(rids_match(bools, rids, bools_start, last_idx, rids_start, rids_end));
            let bools_new = bools.push(Option::None);
            assert(rids_match(bools_new, rids, bools_start, last_idx, rids_start, rids_end));
            assert(rids_match(bools_new, rids, bools_start, bools_end, rids_start, rids_end));
        }

        if last_bool.is_Some() {
            handle_some_case(bools, rids, bools_start, bools_end, rids_start, rids_end, last_idx, last_bool);
        } else {
            handle_none_case(bools, rids, bools_start, bools_end, rids_start, rids_end, last_idx);
        }
    }
}


}
