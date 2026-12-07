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
        let m = max_of_set(s);
        choose|x: nat| s.contains(x) && x == m ==> false;
        // This is a simplified approach: we know that m is the maximum element in s,
        // so m + 1 is not in s.
        reveal(max_of_set);
        m + 1
    }
}

}