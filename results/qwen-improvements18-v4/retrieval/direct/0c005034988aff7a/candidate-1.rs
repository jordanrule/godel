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
            // Prove that the map operation preserves the membership equivalence
            // The map operation f applied to elements of s.insert(x) gives same result as
            // applying f to elements of s, plus f(x)
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y));
        }
    }
}

} // verus!
