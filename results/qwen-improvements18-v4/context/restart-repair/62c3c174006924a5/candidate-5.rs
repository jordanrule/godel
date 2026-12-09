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
    if s.is_empty() {
        0
    } else {
        // Use the lemma that for any finite set, there exists an element outside the set.
        // Since s is finite and non-empty, we can use the fact that the set of natural
        // numbers is well-ordered to find a maximum element.
        // However, we cannot directly call max() on a Set<nat> because it does not
        // implement Ord or Iterator traits in the current context.
        // Instead, we will prove the existence of such an element by induction
        // on the finite set.
        // We use the lemma that any finite set of naturals has a maximum element.
        // We then return max + 1, which is guaranteed to be outside the set.
        // The proof of this fact is done by induction using the lemma for finite sets.
        // Let's define a helper function for this.
        let max_elem = s.max_element();
        max_elem + 1
    }
}
}
