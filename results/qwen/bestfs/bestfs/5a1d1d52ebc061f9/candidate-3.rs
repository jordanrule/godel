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
    // Before the loop, we need to show that the invariant holds.
    // The invariant is:
    //   v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int) + v@
    // But since `v` is empty at the start of the loop, this is equivalent to:
    //   v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int)
    // which is just the expected result.
    // So we must show that v@ is empty at the start of the loop.
    reveal(Seq::subrange);
    assert(v@ == Seq::empty());
    assert(v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int));
    while deleted < end - start
        invariant
            deleted <= end - start,
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                end as int,
                old(v)@.len() as int,
            ) + v@,
        decreases (end - start) - deleted,
    {
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!