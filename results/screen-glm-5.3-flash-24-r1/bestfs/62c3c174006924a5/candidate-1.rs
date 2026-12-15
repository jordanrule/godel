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

proof fn outside(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
    decreases s.len(),
{
    let pred = |st: Set<nat>| exists|r: nat| !st.contains(r);
    assert forall|st: Set<nat>, a: nat|
        pred(st) && st.finite() && !st.contains(a) implies #[trigger] pred(st.insert(a))
    by {
        let w = choose|r: nat| !st.contains(r);
        if w != a {
            assert(!st.insert(a).contains(w));
        } else {
            vstd::set_lib::lemma_set_insert_finite_iff(st, a);
            let m = max_of_set(st.insert(a));
            assert(!st.insert(a).contains(m + 1));
        }
    }
    vstd::set::lemma_finite_set_induct(s, pred);
    choose|r: nat| !s.contains(r)
}

proof fn element_outside_set(s: Set<nat>) -> (r: nat)
    requires
        s.finite(),
    ensures
        !s.contains(r),
{
    outside(s)
}
}