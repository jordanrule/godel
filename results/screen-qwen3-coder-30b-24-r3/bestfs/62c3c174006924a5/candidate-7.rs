use vstd::prelude::*;

fn main() {}

verus!{

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    // Use the fact that for any finite set, there exists an element not in it.
    // We can construct such an element using the choose keyword.
    let r = choose|k: nat| !s.contains(k);
    r
}