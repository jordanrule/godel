use vstd::prelude::*;

fn main() {}

verus! {

proof fn godel_subgoal_0<A>(v: &mut Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= old(v).len(),
        deleted <= end - start,
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int)
            && v.len() == old(v).len() - deleted,
    decreases end - start - deleted
{
    if deleted == end - start {
        return;
    }

    let old_v = old(v);
    let old_len = old_v.len();

    reveal(Seq::subrange);
    assert(v@ == old_v@.subrange(0, start as int) + old_v@.subrange(end as int, old_len as int));
    assert(v.len() == old_len - deleted);

    // Apply the lemma for the remove operation
    let tracked removed = v.tracked_remove(start as int);
    let new_deleted = deleted + 1;
    let new_v = v;

    // The new sequence after removing one element at index start
    let new_seq = old_v@.remove(start as int);
    let new_seq_subrange = new_seq.subrange(0, start as int) + new_seq.subrange((start + 1) as int, old_len as int);
    assert(new_seq_subrange =~= old_v@.subrange(0, start as int) + old_v@.subrange(end as int, old_len as int));

    godel_subgoal_0(v, start, end, new_deleted);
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
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!
