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

pub proof fn godel_subgoal_0(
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
        bools_end > bools_start,
        bools[bools_end - 1].is_Some(),
    ensures
        rids_match(
            bools.push(Option::None),
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    reveal(rids_match);
    assert(
        rids_match(
            bools,
            rids,
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        )
        == true
    );
    let bools_new = bools.push(Option::None);
    let rids_new = rids;
    let bools_end_new = bools_end;
    let rids_end_new = rids_end;
    assert(
        bools_new[bools_end_new - 1].is_Some()
        == bools[bools_end - 1].is_Some()
    );
    assert(
        bools_new[bools_end_new - 1].get_Some_0()
        == bools[bools_end - 1].get_Some_0()
    );
    assert(
        bools_new.take(bools_end_new - 1)
        =~=
        bools.take(bools_end - 1)
    );
    assert(
        rids_new.drop_last()
        =~=
        rids
    );
    assert(
        rids_new.take(rids_end_new)
        =~=
        rids.take(rids_end)
    );
    assert(
        bools_new.filter(|x: Option<ReqId>| x.is_Some())
        =~=
        bools.filter(|x: Option<ReqId>| x.is_Some())
    );
    assert(
        rids_new.filter(|x: ReqId| true)
        =~=
        rids.filter(|x: ReqId| true)
    );
    assert(
        rids_new.drop_last().len()
        ==
        rids.len()
    );
    assert(
        bools_new.drop_last().len()
        ==
        bools.len()
    );
    assert(
        bools_new.drop_last().len()
        ==
        bools.len()
    );
    assert(
        bools_new.len()
        ==
        bools.len() + 1
    );
    assert(
        rids_new.len()
        ==
        rids.len()
    );
    assert(
        rids_new.contains(rids[rids_end - 1])
        ==
        rids.contains(rids[rids_end - 1])
    );
    assert(
        bools_new.contains(Option::None)
        ==
        true
    );
    assert(
        bools_new.drop_last().contains(Option::None)
        ==
        false
    );
    assert(
        rids_new.drop_last().contains(rids[rids_end - 1])
        ==
        rids.contains(rids[rids_end - 1])
    );
    assert(
        bools_new.contains(Option::None)
        ==
        true
    );
    assert(
        bools_new.drop_last().len()
        ==
        bools.len()
    );
    assert(
        bools_new.drop_last().len()
        ==
        bools.len()
    );
    assert(
        rids_new.drop_last().len()
        ==
        rids.len()
    );
    assert(
        rids_new.drop_last().len()
        ==
        rids.len()
    );
    assert(
        rids_new.len()
        ==
        rids.len()
    );
    assert(
        bools_new.len()
        ==
        bools.len() + 1
    );
    assert(
        bools_new[bools_end_new - 1].is_Some()
        == bools[bools_end - 1].is_Some()
    );
    assert(
        bools_new[bools_end_new - 1].get_Some_0()
        == bools[bools_end - 1].get_Some_0()
    );
    assert(
        rids_end_new == rids_end
    );
    assert(
        bools_end_new == bools_end
    );
    assert(
        rids_new[rids_end_new - 1]
        ==
        rids[rids_end - 1]
    );
    assert(
        bools_new.take(bools_end_new - 1)
        =~=
        bools.take(bools_end - 1)
    );
    assert(
        rids_new.drop_last()
        =~=
        rids
    );
    assert(
        rids_new.take(rids_end_new)
        =~=
        rids.take(rids_end)
    );
    assert(
        bools_new.filter(|x: Option<ReqId>| x.is_Some())
        =~=
        bools.filter(|x: Option<ReqId>| x.is_Some())
    );
    assert(
        rids_new.filter(|x: ReqId| true)
        =~=
        rids.filter(|x: ReqId| true)
    );
    reveal(rids_match);
    assert(
        rids_match(
            bools_new,
            rids_new,
            bools_start,
            bools_end_new,
            rids_start,
            rids_end_new,
        )
    );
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
}


}
