use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_erase_step<A>(v: &mut Vec<A>, start: usize)
    requires
        start < old(v).len(),
    ensures
        v@ == old(v)@.remove(start as int),
{
    broadcast use group_seq_axioms;
    assert(v@ == old(v)@.remove(start as int));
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