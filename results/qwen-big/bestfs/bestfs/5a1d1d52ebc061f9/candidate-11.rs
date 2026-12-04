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

proof fn lemma_take_subrange<A>(s: Seq<A>, start: int, end: int, take_len: int)
    requires
        0 <= start <= end <= s.len(),
        0 <= take_len <= end - start,
    ensures
        s.subrange(start, end).take(take_len) == s.take(start + take_len).drop_first(start),
{
    reveal(Seq::subrange);
    reveal(Seq::take);
    reveal(Seq::drop_first);
    assert(s.subrange(start, end).take(take_len) =~= s.take(start + take_len).drop_first(start));
}
}

} // verus!
