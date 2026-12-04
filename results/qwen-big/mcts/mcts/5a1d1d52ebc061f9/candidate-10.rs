use vstd::prelude::*;

fn main() {}

verus! {

proof fn lemma_subrange_bounds<A>(v: &Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= v@.len() as usize,
        deleted <= end - start,
    ensures
        start as int <= (start + deleted) as int,
        0 <= start as int,
        0 <= (start + deleted) as int,
        (start + deleted) as int <= v@.len() as int,
{
    assert(start as int <= (start + deleted) as int) by {
        assert(start <= start + deleted) by {
            assert(deleted >= 0);
        }
    }
    assert(0 <= start as int) by {
        assert(start >= 0);
    }
    assert((start + deleted) as int <= v@.len() as int) by {
        assert(start + deleted <= end);
        assert(end <= v@.len() as usize);
    }
}

proof fn lemma_loop_invariant_preserved<A>(v: &mut Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= old(v).len(),
        deleted < end - start,
    ensures
        start + deleted < old(v)@.len(),
{
    assert(start + deleted < end) by {
        assert(deleted < end - start) by {
            assert(end - start >= 0);
        }
        assert(start + deleted <= start + (end - start)) by {
            assert(deleted <= end - start);
        }
    }
    assert(start + deleted < old(v)@.len()) by {
        assert(end <= old(v)@.len() as usize);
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
            0 <= start as int,
            start as int <= (start + deleted) as int,
            (start + deleted) as int <= old(v)@.len() as int,
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                end as int,
                old(v)@.len() as int,
            ) + (old(v)@.subrange(start as int, (start + deleted) as int)),
        decreases (end - start) - deleted,
    {
        lemma_loop_invariant_preserved(v, start, end, deleted);
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!