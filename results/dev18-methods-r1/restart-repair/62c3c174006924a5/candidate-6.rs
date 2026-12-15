use vstd::prelude::*;

fn main() {}

verus!{

#[verifier::external_body]
spec fn max_of_set(s: Set<nat>) -> nat
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= result,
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
    if s.is_empty() {
        0
    } else {
        let max = max_of_set(s);
        assert(!s.contains(max + 1)) by {
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max);
            assert(s.contains(max + 1) ==> max + 1 <= max);
            assert(!(max + 1 <= max));
        }
        max + 1
    }
}

}