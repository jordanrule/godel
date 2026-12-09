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
        // Base case: empty sequence
        assert(bools.push(Option::None).len() == bools.len() + 1);
        assert(bools.push(Option::None).take(bools_end as int) == bools.take(bools_end as int));
        assert(bools.push(Option::None).skip(bools_start as int) == bools.skip(bools_start as int));
        assert(bools.push(Option::None).filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
    } else {
        // Recursive case
        let last_elem = bools[bools_end - 1];
        if last_elem.is_Some() {
            // Case where the last element is Some(id)
            assert(bools.push(Option::None)[bools_end - 1] == last_elem);
            assert(bools.push(Option::None)[bools_end as int] == Option::None);
            assert(bools.push(Option::None).filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len() + 1);
            assert(bools.push(Option::None).filter(|x| x.is_Some()).take(bools_end as int) == bools.filter(|x| x.is_Some()).take(bools_end as int));
            assert(bools.push(Option::None).filter(|x| x.is_Some()).skip(bools_start as int) == bools.filter(|x| x.is_Some()).skip(bools_start as int));
            assert(bools.push(Option::None).filter(|x| x.is_Some()).drop_last() == bools.filter(|x| x.is_Some()).drop_last());
            assert(bools.push(Option::None).drop_last()[bools_end - 1] == last_elem);
            assert(bools.push(Option::None).drop_last() == bools);
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        } else {
            // Case where the last element is None
            assert(bools.push(Option::None)[bools_end - 1] == last_elem);
            assert(bools.push(Option::None)[bools_end as int] == Option::None);
            assert(bools.push(Option::None).filter(|x| x.is_Some()).len() == bools.filter(|x| x.is_Some()).len());
            assert(bools.push(Option::None).filter(|x| x.is_Some()).take(bools_end as int) == bools.filter(|x| x.is_Some()).take(bools_end as int));
            assert(bools.push(Option::None).filter(|x| x.is_Some()).skip(bools_start as int) == bools.filter(|x| x.is_Some()).skip(bools_start as int));
            assert(rids_match(bools.push(Option::None), rids, bools_start, bools_end, rids_start, rids_end));
        }
    }
}


}
