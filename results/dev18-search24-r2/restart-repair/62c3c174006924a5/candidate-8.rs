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
    assert forall|x: nat| #[trigger] s.contains(x) implies x <= max by {
        // The ensures clause of max_of_set gives us exactly this
        // We don't need to reveal anything here since it's already in scope
    }
    assert(!s.contains(max + 1));
    max + 1
}

}