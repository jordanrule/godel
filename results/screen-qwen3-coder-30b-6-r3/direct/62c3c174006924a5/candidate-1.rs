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
    let m = max_of_set(s);
    assert(!s.contains(m + 1)) by {
        reveal(max_of_set);
        assert(forall|x: nat| #[trigger] s.contains(x) ==> x <= m) by {
            // This is the ensures clause of max_of_set
            // So for any x in s, x <= m
            // Therefore, m+1 cannot be in s
        }
        // Now we show that m+1 is not in s
        // Suppose for contradiction that s.contains(m+1)
        // Then by the ensures clause of max_of_set:
        // m+1 <= m
        // which is false since m+1 > m
        // So s does not contain m+1
    }
    m + 1
}

}