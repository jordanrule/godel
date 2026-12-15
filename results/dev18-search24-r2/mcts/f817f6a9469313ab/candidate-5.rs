use vstd::prelude::*;
use vstd::seq_lib::*;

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
    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);
    
    // We need to show that the new sequences satisfy the same property.
    // Let's consider the two cases based on whether the last element of bools is Some(rid).

    if bools_end == bools_start {
        // Base case: empty range, so both should be empty
        assert(bools_new.len() == bools.len() + 1);
        assert(rids_new.len() == rids.len() + 1);
        assert(bools_new.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
        assert(rids_new.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len() + 1);
        assert(rids_new.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()).push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Non-base case, we proceed by induction on bools_end - bools_start
        let bools_tail = bools.drop_last();
        let rids_tail = rids.drop_last();
        
        // Use lemma to relate lengths after pushing
        lemma_filter_len_push(bools, |x| x.is_Some(), Option::Some(rid));
        lemma_filter_len_push(rids, |x| x.is_Some(), rid);

        // The recursive case depends on whether the last element was Some(_)
        if bools[bools_end - 1].is_Some() {
            // Case where the last element of bools was Some(rid)
            // Then we must have rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
            // and we can recurse on the prefix
            assert(bools_new[bools_end - 1] == Option::Some(rid));
            assert(rids_new[rids_end - 1] == rid);
            
            // Show that the prefix matches
            rids_match_add_rid(
                bools_tail,
                rids_tail,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end - 1,
                rid,
            );
            
            // Now we can conclude from the recursive call that the property holds for the full sequence
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case where the last element of bools was None
            // Then we don't change anything in rids either
            assert(bools_new[bools_end - 1] == Option::None);
            assert(rids_new[rids_end - 1] == rids[rids_end - 1]);
            
            // Recurse on the prefix
            rids_match_add_rid(
                bools_tail,
                rids_tail,
                bools_start,
                bools_end - 1,
                rids_start,
                rids_end,
                rid,
            );
            
            // Conclude from recursive call
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}