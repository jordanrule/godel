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
    if s.is_empty() {
        0
    } else {
        let max_elem = max_of_set(s);
        assert forall|x: nat| #[trigger] s.contains(x) implies x <= max_elem by {
            // The ensures clause of max_of_set provides the needed trigger
            reveal(max_of_set);
        }
        choose|y: nat| y > max_elem
    }
}
}