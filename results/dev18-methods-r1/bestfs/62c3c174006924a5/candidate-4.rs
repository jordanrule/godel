use vstd::prelude::*;
use vstd::set::lemma_finite_set_induct;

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
    let pred = |t: Set<nat>| {
        t.finite() ==> !t.contains(max_of_set(t))
    };
    
    lemma_finite_set_induct(s, pred);
    
    assert(pred(s));
    
    max_of_set(s)
}
}