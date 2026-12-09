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
        // If the set is empty, any natural number is not contained in it.
        // We can return 0, since 0 is not in the empty set.
        assert(!s.contains(0));
        0
    } else {
        // If the set is non-empty, we use the fact that s is finite
        // to construct a value outside the set.
        // We will prove that there exists a natural number not in s.
        // We'll use induction on the size of the set.
        // Since s is finite and non-empty, we can consider the smallest
        // natural number not in s.
        let max_val = choose|x: nat| s.contains(x) == false;
        assert(!s.contains(max_val));
        max_val
    }
}
}
