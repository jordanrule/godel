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

proof fn godel_subgoal_0(s: Set<nat>, bound: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= bound,
    ensures
        !s.contains(bound + 1),
{
    assert(!s.contains(bound + 1)) by {
        if s.contains(bound + 1) {
            assert(bound + 1 <= bound);
        }
    }
}

proof fn lemma_successor_outside_bounded_set(s: Set<nat>, bound: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= bound,
    ensures
        !s.contains(bound + 1),
{
    godel_subgoal_0(s, bound);
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let m = max_of_set(s);
    lemma_successor_outside_bounded_set(s, m);
    m + 1
}
}
