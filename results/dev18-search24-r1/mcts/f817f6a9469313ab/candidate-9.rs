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
        rids_match(bools, rids, bools_start, bools_end, rids_start, rids_end)
            == (bools_end == bools_start ==> rids_end == rids_start)
            || (bools_end != bools_start ==> 
                (bools[bools_end - 1].is_Some() 
                    ==> (rids_end > rids_start 
                        && rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
                        && rids_match(
                            bools,
                            rids,
                            bools_start,
                            (bools_end - 1) as nat,
                            rids_start,
                            (rids_end - 1) as nat,
                        ))
                    || (bools[bools_end - 1].is_None()
                        && rids_match(
                            bools,
                            rids,
                            bools_start,
                            (bools_end - 1) as nat,
                            rids_start,
                            rids_end,
                        )))),
    );

    let bools_new = bools.push(Option::Some(rid));
    let rids_new = rids.push(rid);

    assert(bools_new.len() == bools.len() + 1);
    assert(rids_new.len() == rids.len() + 1);

    // Case analysis on whether bools_end == bools_start
    if bools_end == bools_start {
        assert(bools_new.len() == bools.len() + 1);
        assert(rids_new.len() == rids.len() + 1);
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // bools_end > bools_start
        assert(bools_new[bools_end - 1] == bools[bools_end - 1]);
        assert(bools_new[bools_end] == Option::Some(rid));

        if bools[bools_end - 1].is_Some() {
            // The last element in bools was Some(_)
            assert(bools_new[bools_end - 1].is_Some());
            assert(rids_new[rids_end - 1] == rids[rids_end - 1]);
            assert(rids_new[rids_end] == rid);
            assert(rids_new[rids_end - 1] == bools_new[bools_end - 1].get_Some_0());

            // Now we must show that the recursive part holds
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                (rids_end - 1) as nat,
            ));

            // By induction hypothesis, we know that
            // rids_match(bools, rids, bools_start, (bools_end - 1), rids_start, (rids_end - 1))
            // which is true by our assumption.

            // So we can conclude:
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        } else {
            // The last element in bools was None
            assert(bools_new[bools_end - 1].is_None());
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                (bools_end - 1) as nat,
                rids_start,
                rids_end,
            ));
            assert(rids_match(
                bools_new,
                rids_new,
                bools_start,
                bools_end,
                rids_start,
                rids_end,
            ));
        }
    }
}


}
