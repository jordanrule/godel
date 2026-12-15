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
    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);
    
    // Case analysis on whether bools_end == bools_start
    if bools_end == bools_start {
        assert(bools_new.len() == bools.len() + 1);
        assert(rids_new.len() == rids.len() + 1);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    // Now bools_end > bools_start, so we can look at the last element
    let last_bool = bools[bools_end - 1];
    let last_rid = rids[rids_end - 1];

    // Case 1: last_bool.is_Some()
    if last_bool.is_Some() {
        // We know from precondition that rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
        assert(last_rid == last_bool.get_Some_0());
        
        // By lemma about filter length and push, we have:
        // bools_new.filter(p).len() == bools.filter(p).len() + (if p(rid) { 1 } else { 0 })
        // where p is the predicate that checks if an Option is Some
        
        // The key fact is that bools_new[bools_end - 1] == last_bool 
        // and bools_new[bools_end] == Option::Some(rid)
        // So bools_new[bools_end] is Some(rid), which means the last Some value
        // in bools_new matches the last element in rids_new.
        
        // Let's show the recursive step holds:
        // bools_new.take(bools_end) == bools.take(bools_end)
        // bools_new.skip(bools_end) == bools.skip(bools_end) ++ [Option::Some(rid)]
        // rids_new.take(rids_end) == rids.take(rids_end)
        // rids_new.skip(rids_end) == rids.skip(rids_end) ++ [rid]
        
        // The recursive call should work because we're just adding one element to the end
        // and the last element in bools_new is Some(rid) which corresponds to rid in rids_new
        
        // Prove the recursive condition holds
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
        ));
        
        // Now we need to show:
        // rids_new[rids_end - 1] == bools_new[bools_end - 1].get_Some_0()
        // which is true since bools_new[bools_end - 1] == last_bool == Some(_)
        // and rids_new[rids_end - 1] == rids[rids_end - 1] == last_rid
        
        // And we also need to show that the base case holds:
        // rids_new[rids_end] == rids[rids_end], but this is false!
        // Actually, rids_new[rids_end] does not exist yet.
        // But rids_new[rids_end - 1] should match bools_new[bools_end - 1].
        // The issue is that we have to consider that we added an element at the end.
        
        // Let's be more careful:
        // We want to verify rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end)
        // This means checking if bools_new[bools_end - 1] is Some and it matches rids_new[rids_end - 1],
        // and recursively checking the rest.
        // Since we've already proven the recursive part, we just need to check that:
        // bools_new[bools_end - 1].is_Some() and rids_new[rids_end - 1] == bools_new[bools_end - 1].get_Some_0()
        // Which we know is true by construction.
        
        assert(bools_new[bools_end - 1].is_Some());
        assert(rids_new[rids_end - 1] == bools_new[bools_end - 1].get_Some_0());
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
        ));
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    } else {
        // Case 2: last_bool.is_None()
        // Then we should have rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end)
        // and rids_match(bools_new, rids_new, bools_start, bools_end - 1, rids_start, rids_end) 
        // since we're just extending with None at the end.
        
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end,
        ));
        assert(rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ));
    }
}


}
