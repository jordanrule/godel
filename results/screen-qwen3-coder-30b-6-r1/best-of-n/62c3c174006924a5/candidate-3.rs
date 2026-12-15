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
    let r = max_of_set(s) + 1;
    assert(!s.contains(r)) by {
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s)) by {
            reveal(max_of_set);
        }
        assert(max_of_set(s) < r) by {
            assert(max_of_set(s) + 1 == r);
        }
        assert(!s.contains(r)) by {
            assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s);
            assert(max_of_set(s) < r);
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s));
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= r - 1);
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x < r);
            assert(!s.contains(r));
        }
    }
    r
}

}