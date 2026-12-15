use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        reveal(Set::map);
        reveal(Set::insert);
        if s.contains(x) {
            // If x is already in s, then s.insert(x) = s
            // So both sides become s.map(f).insert(f(x))
            assert(s.insert(x) =~= s);
            assert(s.insert(x).map(f) =~= s.map(f));
            assert(s.map(f).insert(f(x)) =~= s.map(f).insert(f(x)));
        } else {
            // If x is not in s, then s.insert(x) adds x to s
            // The left side becomes (s ∪ {x}).map(f) = s.map(f) ∪ {f(x)}
            // The right side is s.map(f) ∪ {f(x)}
            assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
        }
    }
}

} // verus!