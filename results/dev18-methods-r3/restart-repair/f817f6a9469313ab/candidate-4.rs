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
        assert(bools_new.take(bools_start as int) =~= bools.take(bools_start as int));
        assert(rids_new.take(rids_start as int) =~= rids.take(rids_start as int));
        assert(bools_new.skip(bools_start as int) =~= bools.skip(bools_start as int).push(Option::Some(rid)));
        assert(rids_new.skip(rids_start as int) =~= rids.skip(rids_start as int).push(rid));
        assert(bools_new.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
        assert(rids_new.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()).push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
        return;
    }

    // The recursive case
    let bools_tail = bools.skip(0).take((bools_end - 1) as int);
    let rids_tail = rids.skip(0).take((rids_end - 1) as int);
    let bools_tail_new = bools_new.skip(0).take((bools_end - 1) as int);
    let rids_tail_new = rids_new.skip(0).take((rids_end - 1) as int);

    assert(bools_new[(bools_end - 1) as int] == Option::Some(rid));
    assert(rids_new[(rids_end - 1) as int] == rid);

    // Case 1: bools[bools_end - 1].is_Some()
    if bools[(bools_end - 1) as int].is_Some() {
        // By the assumption that rids_match holds for the original sequences
        // we know that rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
        // and that rids_match holds for the truncated sequences.
        assert(bools[(bools_end - 1) as int].get_Some_0() == rid);
        assert(rids[(rids_end - 1) as int] == rid);

        // Now we show that the recursive call preserves the match property
        rids_match_add_rid(
            bools_tail,
            rids_tail,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            (rids_end - 1) as nat,
            rid,
        );
        
        // We now check the final result
        assert(bools_new.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
        assert(rids_new.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()).push(rid));
        assert(bools_new.skip(bools_start as int).take((bools_end - bools_start) as int) =~= bools.skip(bools_start as int).take((bools_end - bools_start) as int).push(Option::Some(rid)));
        assert(rids_new.skip(rids_start as int).take((rids_end - rids_start) as int) =~= rids.skip(rids_start as int).take((rids_end - rids_start) as int).push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Case 2: !bools[bools_end - 1].is_Some()
        // Then we just recursively call the same function without changing the rids part
        rids_match_add_rid(
            bools_tail,
            rids,
            bools_start,
            (bools_end - 1) as nat,
            rids_start,
            rids_end,
            rid,
        );

        // Check that the final sequence matches
        assert(bools_new.filter(|x| x.is_Some()) =~= bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
        assert(rids_new.filter(|x| x.is_Some()) =~= rids.filter(|x| x.is_Some()).push(rid));
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    }
}


}
