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

proof fn lemma_element_gt_max(s: Set<nat>, max: nat, r: nat)
    requires
        s.finite(),
        max == max_of_set(s),
        r == max + 1,
        forall|x: nat| #[trigger] s.contains(x) ==> x <= max,
    ensures
        !s.contains(r),
{
    assert(s.contains(r) ==> r <= max) by {
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max by {
            reveal(max_of_set);
        }
    }
    assert(r > max);
    assert(!(s.contains(r) ==> r <= max));
    assert(!s.contains(r));
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let max = max_of_set(s);
    assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max by {
        reveal(max_of_set);
    }
    let r = max + 1;
    lemma_element_gt_max(s, max, r);
}
}