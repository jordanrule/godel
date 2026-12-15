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
    assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max_val by {
        ensures forall|x: nat| #[trigger] s.contains(x) ==> x <= max_val;
    }
    let r = max_val + 1;
    assert(!s.contains(r)) by {
        assert forall|x: nat| #[trigger] s.contains(x) ==> x < r by {
            ensures forall|x: nat| #[trigger] s.contains(x) ==> x < r;
            assert(s.contains(x) ==> x <= max_val);
            assert(max_val < r);
        }
    }
}

}