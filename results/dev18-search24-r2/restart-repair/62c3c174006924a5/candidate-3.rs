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
    let max = max_of_set(s);
    reveal(max_of_set);
    assert(!s.contains(max + 1)) by {
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max);
        assert(s.contains(max) ==> max <= max);
        assert(!s.contains(max + 1)) by {
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max);
            assert(s.contains(max + 1) ==> max + 1 <= max);
            assert(max + 1 <= max ==> false);
        }
    }
    max
}
}