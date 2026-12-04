use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_bounds_check<A>(v: &Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= v@.len(),
        deleted <= end - start,
    ensures
        start + deleted < v@.len(),
{
    assert(start + deleted <= end) by {
        assert(start <= end) by {
            // Already required by precondition
        }
        assert(deleted <= end - start) by {
            // Given in lemma precondition
        }
        assert(start + deleted <= end) by {
            // Since deleted <= end - start, we have start + deleted <= end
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
            start + deleted < old(v)@.len(),
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                (start + deleted) as int,
                old(v)@.len() as int,
            ),
        decreases end - start - deleted,
    {
        lemma_bounds_check(v, start, end, deleted);
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!