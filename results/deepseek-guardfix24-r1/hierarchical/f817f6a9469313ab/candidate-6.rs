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

proof fn godel_subgoal_0<A>(s: Seq<A>, x: A, i: nat)
    requires
        i < s.len(),
    ensures
        s.push(x).len() == s.len() + 1,
        s.push(x)[i as int] == s[i as int],
{
    assert(s.push(x).len() == s.len() + 1);
    assert(s.push(x)[i as int] == s[i as int]);
}

proof fn godel_subgoal_1(
    bools: Seq<Option<ReqId>>,
    rids: Seq<ReqId>,
    bools_start: nat,
    bools_end: nat,
    rids_start: nat,
    rids_end: nat,
    b: Option<ReqId>,
    r: ReqId,
    rid: ReqId,
)
    requires
        0 <= bools_start < bools_end <= bools.len(),
        0 <= rids_start < rids_end <= rids.len(),
        bools[bools_end - 1] == Option::Some(rid),
        rids[rids_end - 1] == rid,
        rids_match(
            bools.push(b),
            rids.push(r),
            bools_start,
            bools_end - 1,
            rids_start,
            rids_end - 1,
        ),
    ensures
        rids_match(
            bools.push(b),
            rids.push(r),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
        ),
{
    let bs = bools.push(b);
    let rs = rids.push(r);

    assert(((bools_end - 1) as nat) < bools.len());
    assert(((rids_end - 1) as nat) < rids.len());
    godel_subgoal_0(bools, b, (bools_end - 1) as nat);
    godel_subgoal_0(rids, r, (rids_end - 1) as nat);

    assert((((bools_end - 1) as nat) as int) == bools_end - 1);
    assert((((rids_end - 1) as nat) as int) == rids_end - 1);

    assert(bs[bools_end - 1] == bools[bools_end - 1]);
    assert(rs[rids_end - 1] == rids[rids_end - 1]);
    assert(bs[bools_end - 1] == Option::Some(rid));
    assert(rs[rids_end - 1] == rid);
    assert(bs[bools_end - 1].is_Some());
    assert(bs[bools_end - 1].get_Some_0() == rid);
    assert(rids_match(
        bs,
        rs,
        bools_start,
        bools_end - 1,
        rids_start,
        rids_end - 1,
    ));
    assert(rids_match(
        bs,
        rs,
        bools_start,
        bools_end,
        rids_start,
        rids_end,
    ));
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
}


}
