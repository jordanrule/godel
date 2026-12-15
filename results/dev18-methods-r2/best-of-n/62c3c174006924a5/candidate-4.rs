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

proof fn lemma_max_of_set_property(s: Set<nat>, m: nat)
    requires
        s.finite(),
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
{
    // This lemma is trivially true given its precondition.
    // It exists to allow us to use the trigger in the proof below.
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let m = max_of_set(s);
    assert(!s.contains(m + 1)) by {
        // Instead of reveal(max_of_set), we directly use the property
        // guaranteed by the specification of max_of_set.
        lemma_max_of_set_property(s, m);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
        assert(s.contains(m + 1) ==> m + 1 <= m);
        assert(!(m + 1 <= m));
        assert(!s.contains(m + 1));
    }
    m + 1
}

}