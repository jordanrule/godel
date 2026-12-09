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
        // Otherwise, we take the maximum element in the set and add 1.
        // Since max_of_set is guaranteed to return a value that is >= all elements in s,
        // adding 1 ensures that the result is not in s.
        let max_val = max_of_set(s);
        max_val + 1
    }
}
}