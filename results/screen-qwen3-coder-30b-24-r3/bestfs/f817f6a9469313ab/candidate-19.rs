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

pub proof fn lemma_seq_push_index<A>(s: Seq<A>, a: A, i: int) -> (r: A)
    requires
        0 <= i <= s.len(),
    ensures
        s.push(a)[i] == if i < s.len() { s[i] } else { a },
{
    reveal(Seq::push);
    assert(s.push(a).take(i) =~= s.take(i));
    assert(s.push(a).skip(i) =~= s.skip(i).push(a));
    if i < s.len() {
        assert(s.push(a)[i] == s[i]);
    } else {
        assert(s.push(a)[i] == a);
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
    assert(bools_new.len() == bools.len() + 1);
    assert(rids_new.len() == rids.len() + 1);

    // Case analysis on whether the last element of bools was Some(_)
    if bools[bools_end - 1].is_some() {
        // The last element of bools is Some(rid)
        // So we must have rids[rids_end - 1] == bools[bools_end - 1].get_Some_0()
        // and rids_match holds for the prefix
        lemma_seq_push_index(bools, Option::Some(rid), bools_end);
        assert(bools_new[bools_end] == Option::Some(rid));
        assert(bools_new[bools_end].get_Some_0() == rid);
        assert(rids_new[rids_end] == rid);
        assert(rids_new[rids_end] == bools_new[bools_end].get_Some_0());

        // Now check the recursive case
        assert(bools_new.take(bools_end) =~= bools.take(bools_end));
        assert(rids_new.take(rids_end) =~= rids.take(rids_end));

        // Since the recursive call is valid, we can proceed
        rids_match_add_rid(
            bools.take(bools_end),
            rids.take(rids_end),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
            rid,
        );
    } else {
        // The last element of bools is None
        // So the rids_match should hold unchanged for the prefix
        lemma_seq_push_index(bools, Option::Some(rid), bools_end);
        assert(bools_new[bools_end] == Option::None);
        assert(bools_new.take(bools_end) =~= bools.take(bools_end));
        assert(rids_new.take(rids_end) =~= rids.take(rids_end));
        // No change to rids
        rids_match_add_rid(
            bools.take(bools_end),
            rids.take(rids_end),
            bools_start,
            bools_end,
            rids_start,
            rids_end,
            rid,
        );
    }
}


}
