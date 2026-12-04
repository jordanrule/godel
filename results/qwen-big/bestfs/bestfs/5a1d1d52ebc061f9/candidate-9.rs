use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_erase_helper<A>(v: &mut Vec<A>, start: usize, end: usize, i: int)
    requires
        start <= end <= old(v).len(),
        0 <= i <= (end - start) as int,
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take(i),
{
    if i == 0 {
        assert(v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take(0));
    } else {
        lemma_erase_helper(v, start, end, i - 1);
        let tracked removed = v.tracked_remove(start);
        assert(v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take(i - 1) + Seq::single(removed));
        assert(old(v)@.subrange(end as int, old(v)@.len() as int).take(i - 1) + Seq::single(removed) == old(v)@.subrange(end as int, old(v)@.len() as int).take(i));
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
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take(deleted),
        decreases end - start - deleted,
    {
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!