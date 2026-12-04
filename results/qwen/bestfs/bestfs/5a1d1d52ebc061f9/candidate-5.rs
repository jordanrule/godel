use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_erase_helper<A>(v: &Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= old(v).len(),
        deleted <= end - start,
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted) as int),
{
    if deleted == 0 {
        // Base case: no elements deleted yet
        assert(v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start) as int));
    } else {
        // Inductive case: assume the lemma holds for `deleted - 1`
        lemma_erase_helper(v, start, end, deleted - 1);
        // After one iteration of remove, the sequence is updated
        let new_v = v@.remove(start);
        let old_subrange = old(v)@.subrange(end as int, old(v)@.len() as int);
        let new_subrange = old_subrange.take((end - start - deleted + 1) as int);
        assert(new_v == old(v)@.subrange(0, start as int) + new_subrange);
        // Apply lemma_seq_take_len to show the take length is correct
        assert(new_subrange == old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted) as int));
    }
}

pub fn vec_erase<A>(v: &mut Vec<A>, start: usize, end: usize)
    requires
        start <= end <= old(v).len(),
    ensures
        true,
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
            end as int,
            old(v)@.len() as int,
        ),
{
    let mut deleted = 0;
    while deleted < end - start {
        invariant
            deleted <= end - start,
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted) as int),
        decreases end - start - deleted,
    {
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!