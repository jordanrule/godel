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
    decreases s.len(),
{
    if s.is_empty() {
        0
    } else {
        let max = max_of_set(s);
        let removed = s.remove(max);
        assert(removed.finite()) by {
            lemma_set_remove_finite_iff(s, max);
        }
        let r = element_outside_set(removed);
        assert(!s.contains(r)) by {
            reveal(max_of_set);
            assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max);
            assert(s.contains(max));
            assert(max >= r);
            assert(!removed.contains(r));
            assert(s == removed.insert(max));
        }
        r
    }
}

}