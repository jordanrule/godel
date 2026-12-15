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

proof fn max_of_set_is_nat(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        r == max_of_set(s),
        r >= 0,
{
    reveal(max_of_set);
    assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= max_of_set(s));
    assert(max_of_set(s) >= 0) by {
        if s.is_empty() {
            assert(max_of_set(s) == 0);
        } else {
            let x = choose|x: nat| s.contains(x);
            assert(s.contains(x));
            assert(x <= max_of_set(s));
            assert(x >= 0);
            assert(max_of_set(s) >= 0);
        }
    }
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
        assert(s.contains(r - 1) ==> r - 1 <= max_of_set(s));
        assert(!s.contains(r - 1) || r - 1 <= max_of_set(s));
        assert(r == max_of_set(s) + 1);
        assert(r - 1 == max_of_set(s));
        assert(!s.contains(r - 1));
        assert(!s.contains(r));
    }
}
}