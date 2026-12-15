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
        assert(!s.contains(m + 1)) by {
            reveal(max_of_set);
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
            assert(s.contains(m + 1) ==> m + 1 <= m);
            assert(!(m + 1 <= m));
            assert(!s.contains(m + 1));
        }
        m + 1
    }
}

}