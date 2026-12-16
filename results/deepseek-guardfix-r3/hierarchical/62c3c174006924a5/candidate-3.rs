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

proof fn godel_subgoal_0(b: nat, x: nat)
    requires
        x <= b,
    ensures
        x != b + 1,
{
    assert(x < b + 1);
}

proof fn godel_subgoal_1(s: Set<nat>, b: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= b,
    ensures
        !s.contains(b + 1),
{
    assert(s.contains(b + 1) ==> b + 1 <= b);
    assert(!s.contains(b + 1));
}

proof fn lemma_upper_bound_successor_outside(s: Set<nat>, b: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= b,
    ensures
        !s.contains(b + 1),
{
    godel_subgoal_1(s, b);
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let b = max_of_set(s);
    lemma_upper_bound_successor_outside(s, b);
    b + 1
}
}
