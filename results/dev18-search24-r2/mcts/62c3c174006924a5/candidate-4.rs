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
    let r = max_of_set(s) + 1;
    assert(!s.contains(r)) by {
        reveal(max_of_set);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s));
        assert(s.contains(((r as nat) - 1) as nat) ==> ((r as nat) - 1) as nat <= max_of_set(s));
        assert(((r as nat) - 1) as nat < r);
        assert(s.contains(((r as nat) - 1) as nat) ==> ((r as nat) - 1) as nat <= max_of_set(s));
        assert(!s.contains(((r as nat) - 1) as nat) || ((r as nat) - 1) as nat <= max_of_set(s));
        assert(r == max_of_set(s) + 1);
        assert(((r as nat) - 1) as nat == max_of_set(s));
        assert(!s.contains(((r as nat) - 1) as nat));
        assert(!s.contains(r));
    }
}

}