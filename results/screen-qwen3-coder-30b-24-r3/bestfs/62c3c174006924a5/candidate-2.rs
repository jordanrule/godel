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
    let r = max_of_set(s) + 1;
    assert(!s.contains(r)) by {
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s) 
            spec {
                reveal(max_of_set);
                // The postcondition of max_of_set states that for all x in s, x <= r
                // So if we have s.contains(r), then r <= max_of_set(s)
                // But r = max_of_set(s) + 1, so r > max_of_set(s)
                // This leads to a contradiction
                let x = r;
                assert(s.contains(x) ==> x <= max_of_set(s));
                assert(x > max_of_set(s));
                assert(!s.contains(x));
            }
    }
}
}
