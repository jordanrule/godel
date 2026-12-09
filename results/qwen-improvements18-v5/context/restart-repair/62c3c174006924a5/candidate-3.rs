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
    let empty_set = Set::<nat>::empty();
    assert(s.finite() ==> empty_set.subset_of(s));
    assert(forall|i: nat| !empty_set.contains(i));
    assert(!s.contains(0) || s != empty_set);
    if s == empty_set {
        return 0;
    } else {
        let x = choose|y: nat| !s.contains(y);
        assert(!s.contains(x));
        return x;
    }
}
}
