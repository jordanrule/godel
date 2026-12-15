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
    if bools[bools_end - 1].is_Some() {
        // The last element of bools is Some(rid), so we should have a match
        assert(new_rids.contains(rid)) by {
            reveal(Seq::contains);
            assert(new_rids == rids.push(rid));
            assert(rids.contains(rid) || rids.len() == 0 || new_rids.last() == rid);
            if rids.len() == 0 {
                assert(new_rids.last() == rid);
            } else {
                assert(rids.contains(rid));
            }
        }

        // Manually assert the conditions for lemma_filter_len_push
        assert(new_bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1) by {
            // Triggered by the specific call in the lemma
            assert(new_bools == bools.push(Option::Some(rid)));
            assert(bools.filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
            assert(Option::Some(rid).is_Some());
            lemma_filter_len_push(bools, |x| x.is_Some(), Option::Some(rid));
        };
        
        assert(new_rids.filter(|x| x).len() == rids.filter(|x| x).len() + 1) by {
            // Triggered by the specific call in the lemma
            assert(new_rids == rids.push(rid));
            assert(rid);
            lemma_filter_len_push(rids, |x| x, rid);
        };

        // We now must check that the last element of rids matches the last element of bools
        assert(new_rids[new_rids.len() - 1] == rid);
        assert(new_bools[new_bools.len() - 1] == Option::Some(rid));

        // Recursive case for the prefix
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
            rid,
        );
    } else {
        // The last element of bools is None, so we don't add anything to rids
        assert(new_bools[bools_end] == Option::None);
        assert(new_rids == rids);

        // Since we're not adding anything to rids, just recurse with same indices
        rids_match_add_rid(
            bools,
            rids,
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end,
            rid,
        );
    }
}


}
