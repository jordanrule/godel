use vstd::prelude::*;
use vstd::set::lemma_finite_set_induct;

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
    let mut r = 0nat;
    let mut t = Set::<nat>::empty();
    proof {
        assert(t.finite());
        assert(!t.contains(r));
        lemma_finite_set_induct(s, |t2: Set<nat>| {
            assert(t2.finite());
            if t2.subset_of(s) {
                let a = choose|x: nat| s.contains(x) && !t2.contains(x);
                assert(s.contains(a));
                assert(!t2.contains(a));
                assert(t2.insert(a).subset_of(s));
                assert(t2.insert(a).finite());
                assert(!t2.insert(a).contains(a));
            }
            true
        });
        assert forall|a: nat| s.contains(a) && !t.contains(a) implies t.insert(a).subset_of(s) by {
            if s.contains(a) && !t.contains(a) {
                assert(t.insert(a).subset_of(s));
            }
        }
        assert(t.subset_of(s));
        assert(t.finite());
        assert(!t.contains(r));
        assert(s.contains(r) == false);
    }
    r = max_of_set(s) + 1;
    assert(!s.contains(r));
}
}