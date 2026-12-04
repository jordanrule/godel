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
pub proof fn vec_erase_helper<A>(v: &mut Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= old(v).len(),
        deleted <= end - start,
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted) as int),
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted - 1) as int),
{
    broadcast use group_seq_axioms;
    let old_v = old(v);
    let removed = v.remove(start);
    assert(v@ == old_v@.subrange(0, start as int) + old_v@.subrange(end as int, old_v@.len() as int).take((end - start - deleted - 1) as int));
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
        vec_erase_helper(v, start, end, deleted);
        deleted = deleted + 1;
    }
}
}

} // verus!
