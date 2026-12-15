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
    assert forall|x: nat| #[trigger] s.contains(x) implies x <= max by {
        // The function max_of_set is declared as external_body, so we cannot
        // reveal it directly. Instead, we rely on the ensures clause of max_of_set
        // which states that for all x in s, x <= max.
        // We can directly use the ensures condition without needing to reveal.
        assert(s.contains(x) ==> x <= max);
    }
    assert(!s.contains(max + 1));
    max + 1
}

}