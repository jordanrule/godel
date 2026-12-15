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

    if bools_end == bools_start {
        // Base case: empty range
        assert(bools_new == bools);
        assert(rids_new == rids);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    // Case split on whether the last element in bools is Some or None
    let last_bool = bools[bools_end - 1];
    if last_bool.is_Some() {
        // The last element is Some(rid), so we can check that it matches
        let last_rid = last_bool.get_Some_0();
        assert(last_rid == rids[rids_end - 1]);

        // Now we can proceed by induction
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end - 1));

        // Add the new elements to both sequences
        let bools_rest = bools.skip(bools_end - 1);
        let rids_rest = rids.skip(rids_end - 1);

        // Apply the lemma to show the behavior of push on filter
        assert(bools_new.filter(|x| x.is_Some()) == bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
        assert(rids_new.filter(|x| x.is_Some()) == rids.filter(|x| x.is_Some()).push(rid));

        // Now unfold the definition of rids_match for the updated sequences
        reveal(rids_match);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // The last element is None, so the match should remain unchanged
        assert(rids_match(bools, rids, bools_start, bools_end - 1, rids_start, rids_end));

        // Since bools[bools_end - 1] is None, adding another None does not affect matching
        reveal(rids_match);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
