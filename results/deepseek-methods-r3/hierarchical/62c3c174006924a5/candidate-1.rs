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

proof fn godel_subgoal_0(s: Set<nat>, b: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= b,
    ensures
        !s.contains(b + 1),
{
    if s.contains(b + 1) {
        assert((b + 1) <= b);
    }
    assert(!s.contains(b + 1));
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    arbitrary() //TODO - replace with correct return value and proof
}
}
