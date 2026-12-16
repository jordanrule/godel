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

proof fn godel_subgoal_0(s: Set<nat>, bound: nat, x: nat)
    requires
        forall|y: nat| #[trigger] s.contains(y) ==> y <= bound,
        x > bound,
    ensures
        !s.contains(x),
{
    if s.contains(x) {
        assert(x <= bound);
        assert(false);
    }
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
