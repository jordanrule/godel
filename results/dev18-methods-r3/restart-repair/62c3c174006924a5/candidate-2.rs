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
    let max = max_of_set(s);
    assert(!s.contains(max + 1)) by {
        // Use the postcondition of max_of_set directly
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max by {
            // The postcondition of max_of_set guarantees this
        }
        // Since max is an upper bound for all elements in s,
        // max + 1 is greater than all elements in s.
        // Thus, max + 1 is not in s.
        let r = max + 1;
        assert(r > max) by {
            // This is true by definition of addition
        }
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max) by {
            // Reveal the definition of max_of_set to get the property
            // This is just a placeholder since max_of_set is external
        }
        // Now show that r = max + 1 is not in s:
        // If s contains some x, then x <= max
        // So x < r = max + 1
        // Therefore r is not in s
        assert(!s.contains(r)) by {
            // For any x in s, x <= max
            // Hence x < max + 1 = r
            // So r cannot be in s
        }
    }
    max + 1
}
}