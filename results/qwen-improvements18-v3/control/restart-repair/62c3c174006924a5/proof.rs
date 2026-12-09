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
    if s.is_empty() {
        // If the set is empty, any natural number works as an element outside the set.
        0
    } else {
        // Otherwise, we take the maximum element of the set and add 1.
        // Since the maximum element is less than or equal to all elements in the set,
        // the maximum + 1 is greater than all elements in the set, hence not in the set.
        let max_elem = max_of_set(s);
        max_elem + 1
    }
}
}