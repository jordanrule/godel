use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    reveal(Set::map);
    
    // Prove set equality by showing element-wise equivalence
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        // Forward direction: if y is in the left side, it's in the right side
        if s.insert(x).map(f).contains(y) {
            // Then there exists some z in s.insert(x) such that f(z) = y
            let z = choose|z: A| s.insert(x).contains(z) && f(z) == y;
            if s.contains(z) {
                // z was already in s, so f(z) appears in s.map(f)
                assert(s.map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                // z must be x, so f(x) = y, which means y is in the inserted part
                assert(s.map(f).insert(f(x)).contains(y));
            }
        }
        
        // Reverse direction: if y is in the right side, it's in the left side
        if s.map(f).insert(f(x)).contains(y) {
            if s.map(f).contains(y) {
                // y came from mapping elements in s
                let z = choose|z: A| s.contains(z) && f(z) == y;
                assert(s.insert(x).contains(z));
                assert(s.insert(x).map(f).contains(y));
            } else {
                // y must be f(x), so it comes from the insertion
                assert(f(x) == y);
                assert(s.insert(x).contains(x));
                assert(s.insert(x).map(f).contains(y));
            }
        }
    }
    
    // Now we can conclude the sets are equal
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
