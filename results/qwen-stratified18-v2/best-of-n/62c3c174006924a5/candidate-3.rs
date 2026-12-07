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

proof fn lemma_max_of_set_property(s: Set<nat>, m: nat) -> ()
    requires
        s.finite(),
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
    ensures
        forall|x: nat| #[trigger] s.contains(x) ==> x <= m,
{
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
        let m = max_of_set(s);
        lemma_max_of_set_property(s, m);
        m + 1
    }
}

}