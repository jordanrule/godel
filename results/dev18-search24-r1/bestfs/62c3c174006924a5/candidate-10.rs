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
    let m = max_of_set(s);
    let r = m + 1;
    assert(!s.contains(r)) by {
        reveal(max_of_set);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m);
        assert(s.contains(r - 1) ==> r - 1 <= m);
        assert(!s.contains(r - 1) || r - 1 <= m);
        assert(r == m + 1);
        assert(r - 1 == m);
        assert(!s.contains(r - 1));
        assert(!s.contains(r));
    }
}
}
