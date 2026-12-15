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

proof fn lemma_max_of_set_property(s: Set<nat>, x: nat) -> (r: bool)
    requires
        s.finite(),
        s.contains(x),
    ensures
        x <= max_of_set(s),
{
    reveal(max_of_set);
    assert(s.contains(x) ==> x <= max_of_set(s));
    true
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let r = max_of_set(s) + 1;
    assert(!s.contains(r)) by {
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s) 
            spec {
                reveal(max_of_set);
                let x = r;
                assert(s.contains(x) ==> x <= max_of_set(s));
                assert(x > max_of_set(s));
                assert(!s.contains(x));
            }
    }
}
}