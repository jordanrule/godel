use vstd::prelude::*;

fn main() {}

verus! {

pub proof fn lemma_subrange_bounds<A>(v: Seq<A>, start: int, end: int, deleted: int)
    requires
        0 <= start <= end <= v.len(),
        0 <= deleted <= end - start,
    ensures
        start <= start + deleted,
        0 <= start,
        start <= v.len(),
        start + deleted <= v.len(),
{
    assert(start <= start + deleted) by {
        assert(0 <= deleted) by {
            assert(deleted <= end - start) by {
                // The precondition guarantees deleted <= end - start
            }
            assert(0 <= end - start) by {
                assert(start <= end) by {
                    // The precondition guarantees start <= end
                }
                assert(0 <= end - start) by {
                    // Since start <= end, we have 0 <= end - start
                }
            }
        }
    }
    assert(0 <= start) by {
        // The precondition guarantees 0 <= start
    }
    assert(start <= v.len()) by {
        // The precondition guarantees start <= v.len()
    }
    assert(start + deleted <= v.len()) by {
        // We already proved start <= start + deleted
        // And we know start + deleted <= end (since deleted <= end - start)
        // And we know end <= v.len() (from the precondition)
        // So start + deleted <= v.len()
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
            v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(
                end as int,
                old(v)@.len() as int,
            ) + (old(v)@.subrange(start as int, (start + deleted) as int)),
        decreases (end - start) - deleted,
    {
        lemma_subrange_bounds(old(v), start as int, end as int, deleted as int);
        v.remove(start);
        deleted = deleted + 1;
    }
}

} // verus!