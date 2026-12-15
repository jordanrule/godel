use vstd::prelude::*;
use vstd::set_lib::lemma_set_remove_finite_iff;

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
        let some_elem = choose|x: nat| s.contains(x);
        let smaller_set = s.remove(some_elem);
        reveal(lemma_set_remove_finite_iff);
        assert(smaller_set.finite());
        let r_prime = element_outside_set(smaller_set);
        assert(!smaller_set.contains(r_prime));
        if r_prime == some_elem {
            r_prime + 1
        } else {
            r_prime
        }
    }
}
}