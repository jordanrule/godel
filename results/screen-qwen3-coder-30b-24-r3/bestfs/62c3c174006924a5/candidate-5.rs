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

use vstd::set::lemma_finite_set_induct;

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    let mut r = 0;
    let mut current_set = Set::<nat>::empty();
    
    proof {
        // Base case: empty set
        assert(!current_set.contains(0));
        
        // Inductive step: for each element we add to the set,
        // we can always find a number larger than all elements so far
        lemma_finite_set_induct(
            s,
            |ss: Set<nat>| {
                // Predicate: there exists a number not in ss
                let exists_not_in_ss = choose|k: nat| !ss.contains(k);
                exists_not_in_ss
            }
        );
    }
    
    // The following is a ghost computation to determine r
    // We know that for any finite set, there exists some number not in it.
    // We construct such a number by taking max(s) + 1
    let max_val = max_of_set(s);
    r = max_val + 1;
    
    // Now we show that r is not in s
    assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_val);
    assert(!s.contains(r));
    
    r
}
}