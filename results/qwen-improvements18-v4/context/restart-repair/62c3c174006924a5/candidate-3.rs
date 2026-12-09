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
    assert(!s.contains(r) || s == empty_set || s != empty_set);
    if s == empty_set {
        choose|r: nat| !s.contains(r);
    } else {
        let x = choose|x: nat| !s.contains(x);
        assert(!s.contains(x));
        x
    }
}
}
