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
    let mut r = 0;
    invariant!(forall|i: nat| i < r ==> s.contains(i));
    while r <= s.len()
        decreases s.len() - r
    {
        if s.contains(r) {
            r = r + 1;
        } else {
            break;
        }
    }
    assert(!s.contains(r));
}
}
