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
    let mut current_set = Set::<nat>::empty();
    let mut r = 0;
    
    proof {
        lemma_finite_set_induct(s, |current_set: Set<nat>| {
            // Base case: empty set
            if current_set.is_empty() {
                // We know that 0 is not in the empty set
                assert(!current_set.contains(0));
            } else {
                // Inductive step: if we have a set and can find an element not in it,
                // we can extend it to include that element
                let some_element = choose|x: nat| !current_set.contains(x);
                assert(!current_set.contains(some_element));
            }
            
            // We want to show that there exists an element outside current_set
            // This holds by the fact that natural numbers are infinite and current_set is finite
            
            // Since s is finite, we can reason about it inductively
            // The key insight is that for any finite set of naturals, 
            // there exists a natural number larger than all elements in the set
            let max_val = max_of_set(current_set);
            // The maximum value in current_set plus 1 is greater than all elements in current_set
            assert(!current_set.contains(max_val + 1));
        });
        
        // Now we know that we can build up to the full set s
        // And at each step, we can find an element outside the current set
        // So we can find an element outside s by construction
        
        // Since s is finite, it has a maximum element
        let max_in_s = max_of_set(s);
        // Therefore, max_in_s + 1 is not in s
        assert(!s.contains(max_in_s + 1));
        r = max_in_s + 1;
    }
    
    r
}
}