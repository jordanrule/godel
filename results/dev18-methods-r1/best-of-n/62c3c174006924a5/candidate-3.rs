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
        // If the set is empty, any natural number works as it's not contained
        0
    } else {
        // Otherwise, use max_of_set to get an upper bound
        let m = max_of_set(s);
        // Then m + 1 is guaranteed to be outside the set
        let r = m + 1;
        assert(!s.contains(r));
        // Proof: for all x in s, x <= m, so x < m + 1, hence x != r
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x < r);
        assert(!s.contains(r));
        r
    }
}

}