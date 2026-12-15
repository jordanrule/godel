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
    proof fn helper(s: Set<nat>, pred: spec_fn(Set<nat>) -> bool) 
        requires
            s.finite(),
            pred(Set::empty()),
            forall|sub: Set<nat>, a: nat| pred(sub) && sub.finite() && !sub.contains(a) ==> #[trigger] pred(sub.insert(a)),
        ensures
            pred(s),
        decreases s.len(),
    {
        lemma_finite_set_induct(s, pred);
    }

    let max_val = max_of_set(s);
    let r = max_val + 1;
    
    helper(
        s,
        |sub: Set<nat>| {
            forall|x: nat| #[trigger] sub.contains(x) ==> x <= max_val
        }
    );
    
    assert(!s.contains(r));
}
}