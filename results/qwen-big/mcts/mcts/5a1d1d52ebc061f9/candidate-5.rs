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
proof fn lemma_erase_helper<A>(v: &mut Vec<A>, start: usize, end: usize, deleted: usize)
    requires
        start <= end <= old(v).len(),
        deleted <= end - start,
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted) as int),
    ensures
        v@ == old(v)@.subrange(0, start as int) + old(v)@.subrange(end as int, old(v)@.len() as int).take((end - start - deleted - 1) as int),
{
    let new_v = v@.remove(start);
    let old_subrange = old(v)@.subrange(end as int, old(v)@.len() as int);
    let take_len = (end - start - deleted - 1) as int;

    assert(new_v == old(v)@.subrange(0, start as int) + old_subrange.take(take_len + 1).remove(0));
    assert(new_v == old(v)@.subrange(0, start as int) + old_subrange.take(take_len));

    // Prove that old_subrange.take(take_len + 1).remove(0) equals old_subrange.take(take_len)
    // by using the lemma subrange_of_matching_take
    let l = take_len + 1;
    assert(old_subrange.take(l) == old_subrange.take(l)); // trivial
    assert(old_subrange.take(l).remove(0) == old_subrange.take(l).drop_first()); // seq remove lemma
    assert(old_subrange.take(l).drop_first() == old_subrange.take(l - 1)); // seq take drop_first lemma
    assert(old_subrange.take(l - 1) == old_subrange.take(take_len)); // because l = take_len + 1

    // Apply subrange_of_matching_take lemma
    let s = 0;
    let e = l;
    let a = old_subrange.take(l);
    let b = old_subrange.take(l);
    assert(a.take(l) == b.take(l));
    assert(a.subrange(s, e) == b.subrange(s, e));

    // Specifically for the case where we have take_len + 1 and remove(0)
    let l_plus_one = take_len + 1;
    assert(old_subrange.take(l_plus_one).remove(0) == old_subrange.take(l_plus_one).drop_first());
    assert(old_subrange.take(l_plus_one).drop_first() == old_subrange.take(l_plus_one - 1));
    assert(old_subrange.take(l_plus_one - 1) == old_subrange.take(take_len));

    // Final equality
    assert(old_subrange.take(take_len + 1).remove(0) == old_subrange.take(take_len));
}
} // verus!