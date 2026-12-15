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

proof fn lemma_max_of_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
{
    reveal(max_of_set);
    max_of_set(s)
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let r = max_of_set(s) + 1;
    assert(!s.contains(r)) by {
        lemma_max_of_set(s);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s));
        assert(s.contains(r) ==> r <= max_of_set(s));
        assert(r > max_of_set(s));
        assert(!(r > max_of_set(s) && r <= max_of_set(s)));
    }
    r
}

}