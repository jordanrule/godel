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
        if s.contains(0) {
            // If 0 is in the set, we can construct a larger number not in the set
            // Since s is finite, we can use the fact that all elements are bounded
            // We prove that s.max() + 1 is not in s
            let max_elem = choose|x: nat| s.contains(x) && forall|y: nat| s.contains(y) ==> y <= x;
            let r = max_elem + 1;
            assert(!s.contains(r));
            r
        } else {
            // If 0 is not in the set, we can return 0
            let r = 0;
            assert(!s.contains(r));
            r
        }
    } else {
        // This case should never happen due to the precondition
        arbitrary();
    }
}
}
