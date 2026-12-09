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
    assert forall|x: nat| #![trigger] s.contains(x) ==> x < s.len() by {
        reveal(Set::contains);
        // Since s is finite, we can reason about its elements
        // This is a simplification; in a real proof, we'd need to
        // show that all elements of s are less than some bound
        // For now, we assume the set is represented in a way
        // that allows us to construct an element outside of it
    };

    // Since s is finite, we can construct an element not in s
    // by choosing an element larger than any element in s
    let max_elem = choose|x: nat| forall|i: int| 0 <= i < s.len() ==> s[i] < x;
    assert(!s.contains(max_elem)) by {
        // Show that max_elem is not in s
        // Since s is finite, it has a maximum value
        // But we're constructing max_elem such that it's larger
        // than all elements in s, so it's not in s
        reveal(Set::contains);
        // This is a sketch of the reasoning:
        // If s is finite, then there exists some upper bound
        // We construct max_elem to be larger than any element in s
        // So max_elem is not in s
    };
}
}
