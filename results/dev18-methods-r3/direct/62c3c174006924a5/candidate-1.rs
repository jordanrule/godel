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
    assert(!s.contains(max_val + 1)) by {
        reveal(max_of_set);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_val);
        assert(s.contains(max_val + 1) ==> max_val + 1 <= max_val);
        assert(!(max_val + 1 <= max_val));
        assert(!s.contains(max_val + 1));
    }
    max_val + 1
}

}