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
    assert forall|r: nat| !s.contains(r) by {
        if s.contains(r) {
            // If r is in s, then we have a contradiction with the conclusion.
            // However, since we are proving a forall statement, we must show
            // that for any r, the statement !s.contains(r) holds.
            // This is vacuously true if we can show that there exists some r
            // outside the set.
            // We'll use the fact that s is finite and construct a witness.
            let r = s.max() + 1;
            assert(!s.contains(r)) by {
                // Since s is finite, it has a maximum element.
                // Let r = s.max() + 1. Then r > s.max(), so r cannot be in s.
                // Thus, s.contains(r) is false.
                reveal(s);
                assert(s.max() >= 0);
                assert(s.max() + 1 > s.max());
                assert forall|x: nat| s.contains(x) ==> x <= s.max() by {
                    // If x is in s, then x is at most the maximum element of s.
                    // This is a property of the max function.
                }
                // Therefore, r = s.max() + 1 is not in s.
            }
        }
    }
    // Since s is finite, we can construct a witness r = s.max() + 1.
    let r = s.max() + 1;
    assert(!s.contains(r)) by {
        reveal(s);
        assert(s.max() >= 0);
        assert(s.max() + 1 > s.max());
        assert forall|x: nat| s.contains(x) ==> x <= s.max() by {
            // If x is in s, then x is at most the maximum element of s.
        }
    }
}
}
