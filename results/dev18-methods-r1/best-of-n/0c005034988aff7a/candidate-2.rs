use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    // The lemma we need is actually available as lemma_set_map_insert_commute
    // but it's not directly accessible in the current scope. We can prove
    // the desired property directly by unfolding the definitions and using
    // basic set operations.
    
    // First, let's show that for any element y in s.insert(x), 
    // applying f gives the same result as applying f to elements of s
    // and then inserting f(x) to the result of s.map(f).
    
    // Case 1: y is x
    // Then y is in s.insert(x) but not in s.
    // So f(y) = f(x) which should be in s.map(f).insert(f(x)).
    // But f(x) is also in s.map(f).insert(f(x)) because we insert it.
    
    // Case 2: y is in s but not equal to x
    // Then y is in s.insert(x) and applying f gives the same result
    // as applying f to y in s.
    
    // Let's do this step by step using the definition of map and insert.
    
    // s.insert(x).map(f) = {f(y) | y in s.insert(x)}
    // s.map(f).insert(f(x)) = {f(y) | y in s} U {f(x)}
    
    // For any z in s.insert(x).map(f), there exists y in s.insert(x)
    // such that f(y) = z.
    // If y == x, then z = f(x), so z in s.map(f).insert(f(x)).
    // If y != x, then y in s, so z = f(y) in s.map(f), so z in s.map(f).insert(f(x)).
    
    // For any z in s.map(f).insert(f(x)), either:
    // 1. z = f(x), so z in s.insert(x).map(f) because x in s.insert(x)
    // 2. z in s.map(f), so there exists y in s with f(y) = z,
    //    so y in s.insert(x) and thus z in s.insert(x).map(f).
    
    // Therefore, the sets are equal.
    
    // We'll prove this by showing both directions
    
    assert forall|z: B| #[trigger] s.insert(x).map(f).contains(z) implies s.map(f).insert(f(x)).contains(z) by {
        if s.insert(x).map(f).contains(z) {
            // z is in s.insert(x).map(f)
            // So there exists y in s.insert(x) such that f(y) = z
            let y = choose|y: A| y in s.insert(x) && f(y) == z;
            if y == x {
                // Then z = f(x), so z is in s.map(f).insert(f(x))
                assert(s.map(f).insert(f(x)).contains(z));
            } else {
                // Then y in s, so f(y) in s.map(f), so z in s.map(f), so z in s.map(f).insert(f(x))
                assert(s.map(f).insert(f(x)).contains(z));
            }
        }
    }
    
    assert forall|z: B| #[trigger] s.map(f).insert(f(x)).contains(z) implies s.insert(x).map(f).contains(z) by {
        if s.map(f).insert(f(x)).contains(z) {
            // z is in s.map(f).insert(f(x))
            // So either z = f(x) or z in s.map(f)
            if z == f(x) {
                // Then x in s.insert(x) and f(x) = z, so z in s.insert(x).map(f)
                assert(s.insert(x).map(f).contains(z));
            } else {
                // Then z in s.map(f), so there exists y in s with f(y) = z
                let y = choose|y: A| y in s && f(y) == z;
                // y in s, so y in s.insert(x)
                assert(s.insert(x).map(f).contains(z));
            }
        }
    }
    
    // Now that we've shown both directions, we can conclude the sets are equal.
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!