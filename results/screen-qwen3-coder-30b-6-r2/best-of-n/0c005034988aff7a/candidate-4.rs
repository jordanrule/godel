use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        // Double inclusion: show that each side is a subset of the other
        assert forall|y: B| y in s.insert(x).map(f) implies y in s.map(f).insert(f(x)) by {
            // If y is in s.insert(x).map(f), then there exists some z in s.insert(x) such that f(z) = y
            let z = choose|z: A| z in s.insert(x) && f(z) == y;
            if z == x {
                // Case 1: z = x, so y = f(x), hence y is in s.map(f).insert(f(x))
                assert(y in s.map(f).insert(f(x)));
            } else {
                // Case 2: z != x, so z is in s, and therefore f(z) is in s.map(f), so y = f(z) is in s.map(f).insert(f(x))
                assert(y in s.map(f));
                assert(y in s.map(f).insert(f(x)));
            }
        }

        assert forall|y: B| y in s.map(f).insert(f(x)) implies y in s.insert(x).map(f) by {
            // If y is in s.map(f).insert(f(x)), then either y is in s.map(f) or y = f(x)
            if y in s.map(f) {
                // Then there exists z in s such that f(z) = y
                let z = choose|z: A| z in s && f(z) == y;
                assert(z in s.insert(x));
                assert(y == f(z));
                assert(y in s.insert(x).map(f));
            } else {
                // So y = f(x), which means x is in s.insert(x) and f(x) = y
                assert(f(x) == y);
                assert(x in s.insert(x));
                assert(y in s.insert(x).map(f));
            }
        }
    }
}

} // verus!