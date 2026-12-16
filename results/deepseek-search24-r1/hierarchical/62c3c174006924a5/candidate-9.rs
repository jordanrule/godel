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

proof fn godel_subgoal_2(s: Set<nat>, m: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
    ensures
        !s.contains(m + 1),
{
    assert(!s.contains(m + 1)) by {
        if s.contains(m + 1) {
            assert((m + 1) <= m);
            assert(false);
        }
    };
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
