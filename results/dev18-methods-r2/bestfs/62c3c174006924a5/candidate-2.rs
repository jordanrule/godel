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
    let mut i = 0;
    proof {
        assert forall|i: nat| #[trigger] s.contains(i) ==> i <= r by {
            if s.contains(i) {
                reveal(max_of_set);
                assert(max_of_set(s) >= i);
                assert(max_of_set(s) >= i ==> r >= i);
            }
        }
        let max_val = max_of_set(s);
        assert(!s.contains(max_val + 1));
        r = max_val + 1;
    }
    r
}
}
