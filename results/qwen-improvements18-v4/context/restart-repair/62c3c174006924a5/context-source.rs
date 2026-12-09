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
        // We can construct a natural number not in s by using the lemma
        // that for any finite set, there exists an element outside the set.
        // For a non-empty finite set, we can construct a witness by
        // taking the maximum element in the set and adding 1.
        let max_elem = s.max() as nat;
        max_elem + 1
    }
}
}
