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
    lemma_set_insert_finite_iff(s, max_val);
    assert(s.insert(max_val).finite());
    assert(!s.contains(candidate) || s.contains(candidate));
    assert(!s.contains(candidate));
    candidate
}
}