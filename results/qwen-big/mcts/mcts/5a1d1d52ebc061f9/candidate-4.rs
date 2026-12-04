use vstd::prelude::*;

fn main() {}

verus! {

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

proof fn lemma_erase_helper<A>(v: &mut Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= old(v).len(),
        deleted <= end - start,
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted) as int),
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted - 1) as int),
{
    let new_v = v@.remove(start);
    let old_subrange = old(v)@.subrange(end as int, old(v)@.len() as int);
    let take_len = (end - start - deleted - 1) as int;

    assert(new_v == old(v)@.subrange(0, start as int) + old_subrange.take(take_len + 1).remove(0));
    assert(new_v == old(v)@.subrange(0, start as int) + old_subrange.take(take_len));
}

} // verus!