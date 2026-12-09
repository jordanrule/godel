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
    if s.finite() {
        // Case split on whether the set is empty
        if s.isEmpty() {
            // If s is empty, any natural number is outside s
            // We can return 0 since empty set contains no elements
            reveal(s);
            assert(!s.contains(0));
            return 0;
        } else {
            // If s is non-empty, we can construct an element outside s
            // by using the fact that s is finite and therefore has a maximum element
            let max_elem = s.max();
            assert(!s.contains(max_elem + 1));
            return max_elem + 1;
        }
    } else {
        // This case should never happen due to the precondition
        arbitrary();
    }
}
}
