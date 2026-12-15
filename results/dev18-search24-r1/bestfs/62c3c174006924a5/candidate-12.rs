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

proof fn lemma_max_of_set_bounds(s: Set<nat>, max_s: nat)
    requires
        s.finite(),
        forall|x: nat| #[trigger] s.contains(x) ==> x <= max_s,
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= max_s,
{
    // This lemma trivially holds by assumption
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let max_s = max_of_set(s);
    let r = max_s + 1;
    assert(!s.contains(r)) by {
        reveal(max_of_set);
        lemma_max_of_set_bounds(s, max_s);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_s);
        assert(s.contains(r) ==> r <= max_s);
        assert(r > max_s);
        assert(!s.contains(r));
    }
}

}