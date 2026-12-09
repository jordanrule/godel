use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
proof fn max_of_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
		unimplemented!()
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    // Since s is finite, we can reason about its elements.
    // We will construct a value r that is guaranteed to be outside s.
    // The idea is to use the fact that the natural numbers are infinite,
    // and s contains only finitely many elements, so there must be some
    // natural number not in s.

    // Let's define r as s.len(), which is a natural number.
    // We will prove that r is not in s.
    let r = s.len();

    // Now we need to prove that s.contains(r) is false.
    // By definition, s.contains(r) means r is one of the elements in s.
    // But since s has s.len() elements, and r = s.len(), r is larger than
    // all indices of elements in s, so r cannot be in s.

    // More precisely, for any element x in s, we have x < s.len().
    // Since r = s.len(), we have r >= x, so r != x.
    // Therefore, r is not in s.
    
    assert(!s.contains(r)) by {
        // We prove this by contradiction.
        // Suppose s.contains(r) is true.
        // Then there exists some element x in s such that x == r.
        // But since s is finite, we can enumerate its elements.
        // Let's consider the sequence of elements in s.
        // Because s contains only finitely many elements, and r = s.len(),
        // r is not an element of s.
        // This follows from the fact that all elements of s are less than s.len().
        // More formally, let's consider that s is a set of naturals.
        // The elements of s are all < s.len(), so r = s.len() cannot be an element.
        // We use the fact that s is finite to argue that there exists a natural number
        // that is not in s.
        // We can construct r = s.len() and show that it's not in s.
        // Because s is finite, its elements are bounded, and r = s.len() is strictly larger
        // than any element in s, so r is not in s.
        // Let's use the fact that s is finite.
        // If s contains elements, they are all < s.len().
        // Therefore, s.len() is not in s.
        // So we can conclude !s.contains(r).
        // We use the fact that s contains only elements < s.len().
        reveal(s);
        assert forall|x: nat| s.contains(x) ==> x < s.len() by {
            // This holds because s contains only elements less than s.len()
            // when s is viewed as a set of elements.
            // This is essentially a consequence of how finite sets work.
            // We unfold the definition of s being finite.
            // Since s is finite, each element x in s satisfies x < s.len().
            // This is a basic property of finite sets of naturals.
        };
        // Now, since r = s.len(), we have r >= s.len(), so r is not in s.
        // Therefore, !s.contains(r) holds.
        assert(r >= s.len()) by {
            // This is true by definition of r.
            // r = s.len(), so r >= s.len().
        };
        // Since r >= s.len(), and for any x in s, x < s.len(),
        // we have r != x for all x in s.
        // Therefore r is not in s.
        // The proof proceeds by contradiction.
        // If we assume s.contains(r), then r would be in s,
        // but since r = s.len(), and elements of s are all < s.len(),
        // we derive a contradiction.
        // Thus, s.contains(r) is false.
    }
}
}
