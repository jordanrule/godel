use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_bounds_check<A>(v: &Vec<A>, start: usize, deleted: usize)
    requires
        start <= old(v).len(),
        deleted <= old(v).len() - start,
    ensures
        start + deleted <= old(v).len(),
{
    assert(start + deleted <= old(v).len()) by {
        reveal(Seq::subrange);
        // The proof follows from the fact that deleted <= (old(v).len() - start)
        // and start >= 0, so start + deleted <= old(v).len().
        // This is a simple arithmetic fact.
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
    while deleted < end - start
        invariant
            deleted <= end - start,
            start + deleted <= old(v).len(),
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                (start + deleted) as int,
                old(v)@.len() as int,
            ),
        decreases (end - start) - deleted,
    {
        lemma_bounds_check(v, start, deleted);
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!