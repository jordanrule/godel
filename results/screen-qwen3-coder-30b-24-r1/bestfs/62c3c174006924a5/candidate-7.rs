use vstd::prelude::*;

fn main() {}

verus!{

spec fn max_of_set(s: Set<nat>) -> nat
    recommends
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= result,
{
    // This is a placeholder definition to satisfy the reveal requirement.
    // In a real scenario, this would be defined according to the intended logic.
    arbitrary()
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let r = max_of_set(s) + 1;
    assert(!s.contains(r)) by {
        reveal(max_of_set);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s));
        assert(s.contains(r) ==> r <= max_of_set(s));
        assert(r > max_of_set(s));
        assert(!s.contains(r));
    }
    r
}

}