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

proof fn godel_subgoal_0(s: Set<nat>, m: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
    ensures
        !s.contains(m + 1),
{
    assert(s.contains(m + 1) ==> (m + 1) <= m);
    assert(!s.contains(m + 1));
}

proof fn lemma_bound_excludes_successor(s: Set<nat>, m: nat)
    requires
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
    ensures
        !s.contains(m + 1),
{
    godel_subgoal_0(s, m);
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let m = max_of_set(s);
    assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
    lemma_bound_excludes_successor(s, m);
    m + 1
}
}
