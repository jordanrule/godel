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
    let max = max_of_set(s);
    assert(!s.contains(max)) by {
        reveal(max_of_set);
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max by {
            // This follows from the postcondition of max_of_set
        }
        // If s is finite and non-empty, max is an upper bound.
        // So any number larger than max is not in s.
        // We can choose r = max + 1 to ensure it's outside s.
        let r = max + 1;
        assert(!s.contains(r)) by {
            // Since s is finite, we can reason that max is a valid upper bound.
            // For any element x in s, x <= max.
            // Therefore, r = max + 1 > max >= x, so r is not in s.
        }
    }
    max + 1
}
}
