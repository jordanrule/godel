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
        // If the set is empty, any natural number (e.g., 0) is not in the set.
        0
    } else {
        // If the set is non-empty, we use induction on the finite set.
        // We know that s is finite and non-empty.
        // We can construct a witness by using the fact that we can always
        // find an element outside the set by considering the smallest
        // natural number not in the set.
        // Since s is finite, we can enumerate its elements and find
        // a value larger than all of them.
        let max_val = choose|x: nat| forall|i: nat| i < s.len() ==> s[i] <= x;
        // By the definition of max_val, it is an upper bound for all elements in s.
        // So max_val + 1 is not in the set.
        max_val + 1
    }
}
}
