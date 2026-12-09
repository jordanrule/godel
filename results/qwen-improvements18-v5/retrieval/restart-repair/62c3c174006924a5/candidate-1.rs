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
    let r = s.min();
    assert(!s.contains(r)) by {
        reveal(Set::min);
        assert(s.min() == s@.min()) by {
            assert forall|i: int| 0 <= i < s@.len() implies s@.index(i) >= s.min() by {
                assert(s@.index(i) >= s@.min());
            }
        }
    }
}
}
