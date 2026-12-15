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
let m: nat = max_of_set(s);
assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
assert(s.contains(m + 1) ==> m + 1 <= m) by {
    assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
}
assert(!(m + 1 <= m)) by {}
assert(!(s.contains(m + 1))) by {}
m + 1
}
}
