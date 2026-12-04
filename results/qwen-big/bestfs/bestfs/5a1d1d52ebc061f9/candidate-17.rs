use vstd::prelude::*;

fn main() {}

verus! {

proof fn lemma_erase_step<A>(v: &mut Vec<A>, start: usize)
    requires
        0 <= start < old(v).len(),
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
            (start + 1) as int,
            old(v)@.len() as int,
        ),
{
    let old_v = old(v);
    let removed = v.tracked_remove(start);
    assert(v@ == old_v@.remove(start) + seq![removed]);
    assert(old_v@.remove(start) =~= old_v@.subrange(0, start as int) + old_v@.subrange(
        (start + 1) as int,
        old_v@.len() as int,
    ));
    assert(v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
        (start + 1) as int,
        old(v)@.len() as int,
    ));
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
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                (start + deleted) as int,
                old(v)@.len() as int,
            ),
        decreases end - start - deleted,
    {
        lemma_erase_step(v, start);
        deleted = deleted + 1;
    }
}

} // verus!