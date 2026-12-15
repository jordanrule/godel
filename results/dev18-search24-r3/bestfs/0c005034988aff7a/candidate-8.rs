use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    
    // Prove that for all y in the domain of s.insert(x),
    // if y == x then f(y) == f(x) else f(y) is in the range of s.map(f)
    assert forall|y: A| #[trigger] s.insert(x).contains(y) ==> (y == x ==> f(y) == f(x)) && (y != x ==> s.contains(y) && f(y) in s.map(f)) by {
        if y == x {
            // If y equals x, then f(y) = f(x) trivially
            assert(f(y) == f(x));
        } else {
            // If y != x, then y must be in s (since x is not in s, but y is in s.insert(x))
            assert(s.contains(y));
            // Since y is in s, f(y) is in the range of s.map(f)
            assert(f(y) in s.map(f));
        }
    }

    // Now show that the two sets are equal by extensionality
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
