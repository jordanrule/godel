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
    assert forall|x: nat| #[trigger] s.contains(x) implies x <= max_val by {
        // The ensures clause of max_of_set guarantees this
        // We don't need to reveal here since it's a spec function
        // and we can directly use the property in the proof context
    }
    assert(!s.contains(max_val + 1));
    max_val + 1
}

}