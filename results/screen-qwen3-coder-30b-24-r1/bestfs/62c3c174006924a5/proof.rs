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
    let max_val = max_of_set(s);
    assert(s.contains(max_val) ==> max_val <= max_val);
    let candidate = max_val + 1;
    // Use the fact that s is finite and max_of_set returns a value >= all elements in s
    // Therefore, max_val + 1 is greater than all elements in s, so it's not in s
    assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_val);
    assert(!s.contains(candidate));
    candidate
}
}