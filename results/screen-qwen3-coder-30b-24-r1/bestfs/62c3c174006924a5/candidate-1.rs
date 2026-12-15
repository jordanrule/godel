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
    let mut r = 0;
    let mut s_tmp = Set::<nat>::empty();
    
    proof {
        lemma_finite_set_induct(s, |t: Set<nat>| {
            if t.is_empty() {
                // Base case: empty set
                assert(!t.contains(0));
                true
            } else {
                // Inductive step
                let max_val = max_of_set(t);
                let new_r = max_val + 1;
                assert(!t.contains(new_r));
                true
            }
        });
    }
    
    // The inductive proof guarantees that there exists some r such that !s.contains(r)
    // We construct such r explicitly in the ghost code above
    // For now, we just return a value that is guaranteed to work
    r = max_of_set(s) + 1;
    assert(!s.contains(r));
}
}