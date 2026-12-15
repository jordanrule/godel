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
    let max_s = max_of_set(s);
    let r = max_s + 1;
    assert(!s.contains(r)) by {
        reveal(max_of_set);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_s) by {
            assert forall|x: nat| s.contains(x) implies x <= max_s by {
                // This follows from the postcondition of max_of_set
            }
        }
        assert(s.contains(r) ==> r <= max_s);
        assert(r > max_s);
        assert(!s.contains(r));
    }
}

}