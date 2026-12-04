use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_subrange_empty_when_deleted_is_zero<A>(v: Seq<A>, start: int, deleted: int)
    requires
        0 <= start <= v.len(),
        deleted == 0,
    ensures
        v.subrange(start, start + deleted).len() == 0,
{
    assert(v.subrange(start, start + deleted).len() == v.subrange(start, start).len());
    assert(v.subrange(start, start).len() == 0);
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
    while deleted < end - start
        invariant
            deleted <= end - start,
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                end as int,
                old(v)@.len() as int,
            ) + (old(v)@.subrange(start as int, (start + deleted) as int)),
        decreases end - start - deleted,
    {
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!