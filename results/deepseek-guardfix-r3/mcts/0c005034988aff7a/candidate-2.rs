use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
vstd::set_lib::lemma_map_union_commute(s, Set::empty().insert(x), f);
assert(s.union(Set::empty().insert(x)) =~= s.insert(x));
assert(Set::empty().insert(x).map(f) =~= Set::empty().insert(f(x)));
assert(s.map(f).union(Set::empty().insert(f(x))) =~= s.map(f).insert(f(x)));
assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

} // verus!
