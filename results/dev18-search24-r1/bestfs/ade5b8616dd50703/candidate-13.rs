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
    let bools_new = bools.push(Option::None);
    let bools_end_new = bools_end;
    let bools_start_new = bools_start;
    let rids_start_new = rids_start;
    let rids_end_new = rids_end;

    if bools_end == bools_start {
        // Base case: empty sequences
        assert(bools_new == bools);
        assert(rids_match(bools_new, rids, bools_start_new, bools_end_new, rids_start_new, rids_end_new));
    } else {
        // Inductive case: non-empty sequences
        let last_bool = bools[bools_end - 1];
        let last_rid = rids[rids_end - 1];

        if let Option::Some(_) = last_bool {
            // The last element of bools was Some(_), so we should match against the last rid
            assert(last_bool.get_Some_0() == last_rid);
            // Now we push None to bools, which should not affect the matching logic since it's not a Some value
            // We can apply the inductive hypothesis on the prefix
            let bools_prefix = bools.take((bools_end - 1) as int);
            let rids_prefix = rids.take((rids_end - 1) as int);
            let bools_new_prefix = bools_prefix.push(Option::None);

            // By induction hypothesis, the property holds for the prefix
            rids_match_add_none(bools_prefix, rids_prefix, bools_start, (bools_end - 1) as nat, rids_start, (rids_end - 1) as nat);

            // Now we must show that appending None to bools preserves the property
            // The key insight is that we're adding None at the end, so it doesn't affect the matching
            // because None doesn't contribute any RID to match
            let none_seq = Seq::new(1, |i| if i == 0 { Option::None } else { arbitrary() });
            assert(bools_new == bools_new_prefix + none_seq);
            assert(rids_match(bools_new, rids, bools_start_new, bools_end_new, rids_start_new, rids_end_new));
        } else {
            // The last element of bools was None, so it does not contribute to matching
            // Pushing another None shouldn't change anything
            // Let's unfold the definition recursively and proceed
            let none_seq = Seq::new(1, |i| if i == 0 { Option::None } else { arbitrary() });
            assert(bools_new == bools + none_seq);
            assert(rids_match(bools_new, rids, bools_start_new, bools_end_new, rids_start_new, rids_end_new));
        }
    }
}


}
