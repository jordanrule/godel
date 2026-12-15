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
        // Inductive case: bools_end > bools_start
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        if last_bool.is_Some() {
            // The last element in bools is Some(rid)
            assert(last_bool.get_Some_0() == last_rid);
            // Recursive call on the prefix
            reveal(rids_match);
            rids_match_add_rid(
                bools.take(bools_end - 1),
                rids.take(rids_end - 1),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );
            // Now we know that rids_match(bools.take(bools_end - 1), rids.take(rids_end - 1), ...) holds
            // So the last elements match and the prefixes also match
            // Adding the new element should preserve this property
            // We must show that the updated sequence still satisfies the condition
            assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
            assert(rids.push(rid).len() == rids.len() + 1);
            // The new last element in bools is Some(rid) which matches the new last element in rids
            // And the prefix matches by induction
            reveal(rids_match);
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            // No new RID is added to rids
            // The prefix remains unchanged except for the addition of None at the end
            // But since the last element of bools is None, it doesn't contribute to matching
            // Therefore, we just recursively check the prefix without changing rids_end
            reveal(rids_match);
            rids_match_add_rid(
                bools.take(bools_end - 1),
                rids,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
            // Since bools[bools_end - 1] is None, the result of rids_match does not depend on rids_end
            // It is equivalent to checking the same condition on the shorter sequences
            assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
            assert(rids.push(rid).len() == rids.len() + 1);
            reveal(rids_match);
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
