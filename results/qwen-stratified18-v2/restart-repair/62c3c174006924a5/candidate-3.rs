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
    let max_elem = max_of_set(s);
    assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max_elem by {
        reveal(max_of_set);
    }
    let r = max_elem + 1;
    assert(!s.contains(r)) by {
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max_elem by {
            reveal(max_of_set);
        }
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_elem);
        assert(s.contains(r) ==> r <= max_elem);
        assert(r > max_elem);
        assert(!s.contains(r));
    }
}
}
