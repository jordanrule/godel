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
    let len = bools.len();
    assert(new_bools.len() == len + 1);
    assert(new_rids.len() == rids.len() + 1);
    assert(new_bools[bools_end as int] === Option::Some(rid));
    assert(new_rids[rids_end as int] === rid);

    if bools_end == bools_start {
        assert(rids_end == rids_start);
        assert(new_bools === bools);
        assert(new_rids === rids);
        assert(new_bools.filter(|x| x.is_Some()) === bools.filter(|x| x.is_Some()));
        assert(new_rids.filter(|x| true) === rids.filter(|x| true));
        assert(new_bools === bools);
        assert(new_rids === rids);
    } else {
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];
        if last_bool.is_Some() {
            assert(last_bool === Option::Some(last_rid));
            assert(new_bools[bools_end - 1 as int] === last_bool);
            assert(new_rids[rids_end - 1 as int] === last_rid);
            assert(new_bools[bools_end as int] === Option::Some(rid));
            assert(new_rids[rids_end as int] === rid);
            assert(new_bools.take(bools_end as int) === bools.take(bools_end as int));
            assert(new_rids.take(rids_end as int) === rids.take(rids_end as int));
            assert(new_bools.drop_last() === bools);
            assert(new_rids.drop_last() === rids);
            assert(new_bools.filter(|x| x.is_Some()) === bools.filter(|x| x.is_Some()).push(Option::Some(rid)));
            assert(new_rids.filter(|x| true) === rids.filter(|x| true).push(rid));
            assert(rids_match(new_bools.drop_last(), new_rids.drop_last(), bools_start, bools_end - 1, rids_start, rids_end - 1));
        } else {
            assert(new_bools[bools_end - 1 as int] === last_bool);
            assert(new_rids[rids_end - 1 as int] === last_rid);
            assert(new_bools.take(bools_end as int) === bools.take(bools_end as int));
            assert(new_rids.take(rids_end as int) === rids.take(rids_end as int));
            assert(new_bools.drop_last() === bools);
            assert(new_rids.drop_last() === rids);
            assert(new_bools.filter(|x| x.is_Some()) === bools.filter(|x| x.is_Some()));
            assert(new_rids.filter(|x| true) === rids.filter(|x| true));
            assert(rids_match(new_bools.drop_last(), new_rids.drop_last(), bools_start, bools_end - 1, rids_start, rids_end));
        }
    }
}


}
