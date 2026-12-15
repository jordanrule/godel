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
    } else {
        // Inductive step
        let bools_last = bools[bools_end - 1];
        let rids_last = rids[rids_end - 1];

        if let Option::Some(_) = bools_last {
            // The last element in bools is Some(rid)
            assert(bools_new[bools_end as int] === Option::Some(rid));
            assert(rids_new[rids_end as int] === rid);
            assert(rids_new.take(rids_end as int) === rids.take(rids_end as int));
            assert(bools_new.take(bools_end as int) === bools.take(bools_end as int));

            // By induction hypothesis, we can show that the prefix matches
            rids_match_add_rid(
                bools.take(bools_end as int),
                rids.take(rids_end as int),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
                rid,
            );

            // Now check the suffix
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element in bools is None
            assert(bools_new[bools_end as int] === Option::None);
            assert(rids_new[rids_end as int] === rid);
            assert(rids_new.take(rids_end as int) === rids.take(rids_end as int));
            assert(bools_new.take(bools_end as int) === bools.take(bools_end as int));

            // Recurse on the prefix
            rids_match_add_rid(
                bools.take(bools_end as int),
                rids.take(rids_end as int),
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
                rid,
            );
            assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
