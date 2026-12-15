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
    assert(
        bools.push(Option::Some(rid)).len() == bools.len() + 1
    ) by {
        assert(bools.push(Option::Some(rid)).contains(Option::Some(rid)) <==> Option::Some(rid) == Option::Some(rid) || bools.contains(Option::Some(rid))) by {
            lemma_seq_contains_after_push(bools, Option::Some(rid), Option::Some(rid));
        };
        assert(bools.contains(Option::Some(rid)) == false) by {
            lemma_seq_contains(bools, Option::Some(rid));
        };
        assert(bools.push(Option::Some(rid)).contains(Option::Some(rid)));
    };
    if bools_end == bools_start {
        // Base case: empty range
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let new_bools = bools.push(Option::Some(rid));
        let new_rids = rids.push(rid);
        let last_idx = (bools_end - 1) as nat;
        if new_bools[last_idx].is_Some() {
            // The last element in bools is Some(rid), so we expect it to match
            assert(new_rids[last_idx] == new_bools[last_idx].get_Some_0()) by {
                assert(new_bools[last_idx] == Option::Some(rid));
                assert(new_rids[last_idx] == rid);
            };
            // Recurse on the prefix
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                last_idx,
                rid,
            );
        } else {
            // The last element in bools is None, so we don't increment rids_end
            // Just recurse on the prefix
            rids_match_add_rid(
                bools,
                rids,
                bools_start,
                last_idx,
                rids_start,
                rids_end,
                rid,
            );
        }
    }
}


}
