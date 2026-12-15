use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    let lhs = s.insert(x).map(f);
    let rhs = s.map(f).insert(f(x));
    assert forall|y: B| lhs.contains(y) <==> rhs.contains(y) by {
        // unfold map on s.insert(x)
        assert(lhs.contains(y) <==>
            (s.contains(x) && f(x) == y)
            || exists|a: A| #[trigger] s.contains(a) && f(a) == y);
        // unfold map on s
        assert(s.map(f).contains(y) <==>
            exists|a: A| #[trigger] s.contains(a) && f(a) == y);
        // unfold insert membership on rhs
        assert(rhs.contains(y) <==> f(x) == y || s.map(f).contains(y));
        // the two conditions are equivalent
        assert((s.contains(x) && f(x) == y)
            || exists|a: A| #[trigger] s.contains(a) && f(a) == y)
            <==> (f(x) == y || exists|a: A| #[trigger] s.contains(a) && f(a) == y);
    }
    assert(lhs =~= rhs);
    assert(lhs == rhs);
}

} // verus!