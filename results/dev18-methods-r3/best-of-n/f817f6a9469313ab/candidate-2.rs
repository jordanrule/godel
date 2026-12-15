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
    
    // Case analysis on whether the last element of bools is Some
    if bools[bools_end - 1].is_Some() {
        assert(bools_new[bools_end].is_Some());
        assert(bools_new[bools_end].get_Some_0() == rid);
        assert(rids_new[rids_end] == rid);
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));
        
        // Apply the lemma to show that pushing rid preserves the length relationship
        lemma_filter_len_push(bools, |x| x.is_Some(), Option::Some(rid));
        assert(bools_new.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
        assert(rids_new.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len() + 1);
        
        // The base case is handled correctly because the recursive call ensures correctness
        // of the prefix up to bools_end - 1, and we've just added the matching pair.
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // If the last element of bools was None, then adding a new Some(rid) should not affect
        // the length of the matched sequence since rid isn't matched.
        assert(bools_new[bools_end].is_Some());
        assert(bools_new[bools_end].get_Some_0() == rid);
        assert(rids_new[rids_end] == rid);
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));
        
        // Apply the lemma to show that pushing rid preserves the length relationship
        lemma_filter_len_push(bools, |x| x.is_Some(), Option::Some(rid));
        assert(bools_new.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
        assert(rids_new.filter(|x| x.is_Some()).len() == rids.filter(|x| x.is_Some()).len() + 1);
        
        // Again, the base case is handled properly by the recursive call
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}

proof fn lemma_filter_len_push<A>(self_: Seq<A>, p: spec_fn(A) -> bool, elem: A)
    requires
        0 <= self_.len(),
    ensures
        self_.push(elem).filter(p).len() == self_.filter(p).len() + (if p(elem) { 1 } else { 0 }),
{
    reveal(vstd::seq_lib::lemma_filter_len_push);
    vstd::seq_lib::lemma_filter_len_push(self_, p, elem);
}

}