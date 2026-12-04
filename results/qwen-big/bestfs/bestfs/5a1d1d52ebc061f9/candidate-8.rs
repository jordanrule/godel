use vstd::prelude::*;

fn main() {}

verus! {

proof fn lemma_start_plus_deleted_bound<A>(v: &Vec<A>, start: usize, deleted: usize)
    requires
        start <= old(v).len(),
        deleted <= old(v).len() - start,
    ensures
        start + deleted < old(v).len(),
{
    assert(start + deleted <= old(v).len() - start + start) by {
        assert forall|i: int| 0 <= i < deleted ==> i + start < old(v)@.len() by {
            reveal_seq(old(v)@);
            assert(i < old(v)@.len() - start) by {
                assert(deleted <= old(v)@.len() - start);
                assert(i < deleted);
            }
        }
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
        lemma_start_plus_deleted_bound(v, start, deleted);
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!