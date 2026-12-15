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
    if bools_end == bools_start {
        // Base case: empty range
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(rids.len() == rids_end - rids_start);
        assert(rids_end == rids_start);
        assert((bools.push(Option::None)).len() == bools.len() + 1);
        assert((bools.push(Option::None)).take(bools_end as int).len() == bools.take(bools_end as int).len());
        assert((bools.push(Option::None)).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
        assert((bools.push(Option::None)).drop_last().len() == bools.len());
        assert((bools.push(Option::None)).last() == Option::None);
        assert((bools.push(Option::None)).contains(Option::None));
        assert((bools.push(Option::None)).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
        assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
    } else {
        // Recursive case
        let last_idx = (bools_end - 1) as nat;
        let bools_last = bools[last_idx];
        if bools_last.is_Some() {
            // The last element of bools is Some(id)
            let id = bools_last.get_Some_0();
            // By precondition, we know that rids_match holds for the smaller range
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end - 1);
            // Now we must show that rids_match holds for the larger bools
            // We unfold the definition of rids_match for bools.push(Option::None) at the last position
            assert((bools.push(Option::None))[bools_end as int] === Option::None);
            assert((bools.push(Option::None)).len() == bools.len() + 1);
            assert((bools.push(Option::None)).take(bools_end as int).len() == bools.take(bools_end as int).len());
            assert((bools.push(Option::None)).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
            assert((bools.push(Option::None)).drop_last().len() == bools.len());
            assert((bools.push(Option::None)).last() == Option::None);
            assert((bools.push(Option::None)).contains(Option::None));
            assert((bools.push(Option::None)).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // The last element of bools is None
            rids_match_add_none(bools, rids, bools_start, last_idx, rids_start, rids_end);
            assert((bools.push(Option::None))[bools_end as int] === Option::None);
            assert((bools.push(Option::None)).len() == bools.len() + 1);
            assert((bools.push(Option::None)).take(bools_end as int).len() == bools.take(bools_end as int).len());
            assert((bools.push(Option::None)).skip(bools_start as int).len() == bools.skip(bools_start as int).len());
            assert((bools.push(Option::None)).drop_last().len() == bools.len());
            assert((bools.push(Option::None)).last() == Option::None);
            assert((bools.push(Option::None)).contains(Option::None));
            assert((bools.push(Option::None)).filter(|x: Option<ReqId>| x.is_Some()).len() == bools.filter(|x: Option<ReqId>| x.is_Some()).len());
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}

}