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

proof fn godel_subgoal_0(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= r,
    decreases s.len(),
{
    if s.is_empty() {
        assert(forall|x: nat| !s.contains(x));
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= r) by {
            assert forall|x: nat| #[trigger] s.contains(x) implies x <= r by {
                assert(!s.contains(x));
            }
        }
    } else {
        let max_elem = choose|x: nat| s.contains(x);
        assert(s.contains(max_elem));
        assert forall|x: nat| #[trigger] s.contains(x) implies x <= max_elem by {
            assert(s.contains(x));
            assert(x <= max_elem);
        }
        reveal(s);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_elem);
    }
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    arbitrary() //TODO - replace with correct return value and proof
}
}
