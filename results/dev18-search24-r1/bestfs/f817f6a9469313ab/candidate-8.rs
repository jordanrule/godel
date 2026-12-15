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

pub proof fn lemma_seq_index_nat_to_int<A>(s: Seq<A>, i: nat) -> (r: A)
    requires
        0 <= i < s.len(),
    ensures
        s[i] === s[int_of_nat(i)],
{
    reveal(Seq::spec_index);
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
    lemma_seq_index_nat_to_int(bools_new, bools_end);
    assert(bools_new[bools_end] === Option::Some(rid));
    if bools_new[bools_end].is_Some() {
        // The last element in bools_new is Some(rid)
        lemma_seq_index_nat_to_int(bools_new, bools_end - 1);
        lemma_seq_index_nat_to_int(bools, bools_end - 1);
        assert(bools_new[bools_end - 1] === bools[bools_end - 1]);
        lemma_seq_index_nat_to_int(rids_new, rids_end);
        assert(rids_new[rids_end] === rid);
        assert(rids_new[rids_end] === bools_new[bools_end - 1].get_Some_0());
        assert(rids_match(bools_new, rids_new, bools_start, bools_end, rids_start, rids_end));
    } else {
        // This case cannot happen since we're adding Some(rid) at the end
        assert(false);
    }
}

}