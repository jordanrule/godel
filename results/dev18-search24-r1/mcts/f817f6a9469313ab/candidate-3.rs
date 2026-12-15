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
        assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
        assert(rids.push(rid).len() == rids.len() + 1);
        assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, bools_end, rids_start, rids_end));
    } else {
        let last_bool = bools[bools_end - 1];
        if matches!(last_bool, Option::Some(_)) {
            let last_rid = last_bool.get_Some_0();
            assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
            assert(rids.push(rid).len() == rids.len() + 1);
            assert(bools.push(Option::Some(rid)).take((bools_end as int)) == bools.take((bools_end as int)));
            assert(bools.push(Option::Some(rid)).skip((bools_end as int)) == Seq::<Option<ReqId>>::empty().push(Option::Some(rid)));
            assert(rids.push(rid).take((rids_end as int)) == rids.take((rids_end as int)));
            assert(rids.push(rid).skip((rids_end as int)) == Seq::<ReqId>::empty().push(rid));
            assert(bools.push(Option::Some(rid)).drop_last() == bools);
            assert(rids.push(rid).drop_last() == rids);
            assert(bools[bools_end - 1] == last_bool);
            assert(rids[rids_end - 1] == last_rid);
            assert(bools.push(Option::Some(rid))[(bools_end as int)] == Option::Some(rid));
            assert(rids.push(rid)[(rids_end as int)] == rid);
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat));
        } else {
            assert(bools.push(Option::Some(rid)).len() == bools.len() + 1);
            assert(rids.push(rid).len() == rids.len() + 1);
            assert(bools.push(Option::Some(rid)).take((bools_end as int)) == bools.take((bools_end as int)));
            assert(bools.push(Option::Some(rid)).skip((bools_end as int)) == Seq::<Option<ReqId>>::empty().push(Option::Some(rid)));
            assert(rids.push(rid).take((rids_end as int)) == rids.take((rids_end as int)));
            assert(rids.push(rid).skip((rids_end as int)) == Seq::<ReqId>::empty().push(rid));
            assert(bools.push(Option::Some(rid)).drop_last() == bools);
            assert(rids.push(rid).drop_last() == rids);
            assert(rids_match(bools, rids, bools_start, (bools_end - 1) as nat, rids_start, rids_end));
            assert(rids_match(bools.push(Option::Some(rid)), rids.push(rid), bools_start, (bools_end - 1) as nat, rids_start, rids_end));
        }
    }
}


}
