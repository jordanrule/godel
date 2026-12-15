use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    // The lemma `lemma_set_map_insert_commute` from vstd::set_lib is not directly accessible
    // in this scope, so we must prove the property directly using the definition of map.
    
    // We will show that for any element y in the domain of s.insert(x).map(f),
    // it is also in the domain of s.map(f).insert(f(x)), and vice versa.
    // Then we show they map to the same value.

    assert forall|y: A| #[trigger] s.insert(x).contains(y) ==> s.map(f).insert(f(x)).contains(f(y)) by {
        if s.contains(y) {
            // If y is in s, then it is also in s.insert(x)
            assert(s.insert(x).contains(y));
            // Since y is in s, f(y) is in s.map(f)
            assert(s.map(f).contains(f(y)));
            // Therefore f(y) is in s.map(f).insert(f(x))
            assert(s.map(f).insert(f(x)).contains(f(y)));
        } else {
            // If y is not in s, then y must be x
            assert(y == x);
            // So f(y) = f(x) is in s.map(f).insert(f(x))
            assert(s.map(f).insert(f(x)).contains(f(y)));
        }
    }

    assert forall|y: A| #[trigger] s.map(f).insert(f(x)).contains(y) ==> s.insert(x).contains(y) by {
        if s.map(f).contains(y) {
            // If y is in s.map(f), there exists some z in s such that f(z) = y
            let z = choose|z: A| s.contains(z) && f(z) == y;
            assert(s.contains(z));
            assert(s.insert(x).contains(z));
        } else {
            // If y is not in s.map(f), then y must be f(x)
            assert(y == f(x));
            // So x must be in s.insert(x)
            assert(s.insert(x).contains(x));
        }
    }

    // Now we show that for elements in the intersection of domains, they map to the same value
    assert forall|y: A| #[trigger] s.insert(x).contains(y) && s.map(f).insert(f(x)).contains(y) ==> f(y) == f(y) by {
        // Trivially true
    }

    // By extensionality of sets
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!