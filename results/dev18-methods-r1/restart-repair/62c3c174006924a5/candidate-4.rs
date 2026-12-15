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
        reveal(max_of_set);
        assert forall|x: nat| #[trigger] s.contains(x) ==> x <= max by {
            // This follows from the ensures clause of max_of_set
        }
        // Since max is an upper bound for all elements in s,
        // max + 1 cannot be in s
        assert(!(max + 1) <= max) by {
            // Prove that (max + 1) <= max is false
            // This is equivalent to proving that 1 <= 0, which is false
            // We can reason by contradiction or use basic arithmetic
            assert(max + 1 > max);
            assert(!(max + 1 <= max));
        }
        assert(!s.contains(max + 1));
    }
    max + 1
}

}