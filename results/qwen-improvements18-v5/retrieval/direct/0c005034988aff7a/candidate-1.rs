use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
            assert forall|a: A| #[trigger] s.insert(x).contains(a) <==> s.contains(a) || a == x by {
                // Base case: s.insert(x).contains(a) is true iff a is in s or a equals x
                // This follows from the definition of insert
            };
            assert forall|a: A| #[trigger] s.contains(a) <==> s.insert(x).contains(a) || a == x by {
                // Reverse direction: if a is in s, then a is also in s.insert(x)
                // If a equals x, then a is in s.insert(x)
            };
            // Using the map definition, we know that y is in map(f) of a set iff
            // there exists an element a such that f(a) == y and a is in the set.
            // The equivalence follows from the fact that insert(x) only adds x,
            // and f(x) is the only new element in the image.
        }
    }
}

} // verus!
