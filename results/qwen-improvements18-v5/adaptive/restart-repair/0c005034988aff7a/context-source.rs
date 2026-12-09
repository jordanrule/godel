use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|a: A| s.insert(x).map(f).contains(f(a)) <==> s.map(f).insert(f(x)).contains(f(a)) by {
        assert(s.insert(x).map(f).contains(f(a)) <==> s.map(f).contains(f(a)) || s.insert(x).map(f).contains(f(x)) <==> s.map(f).contains(f(x)) && s.insert(x).map(f).contains(f(a)) <==> s.map(f).contains(f(a)) && s.insert(x).map(f).contains(f(x)) <==> s.map(f).contains(f(x))) by {
            // Case analysis on whether `a` is equal to `x`
            if a == x {
                assert(s.insert(x).map(f).contains(f(x)));
                assert(s.map(f).insert(f(x)).contains(f(x)));
                assert(s.map(f).contains(f(x)) <==> false);
                assert(s.insert(x).map(f).contains(f(a)) <==> s.map(f).insert(f(x)).contains(f(a)));
            } else {
                assert(s.insert(x).map(f).contains(f(a)) <==> s.map(f).contains(f(a)));
                assert(s.map(f).insert(f(x)).contains(f(a)) <==> s.map(f).contains(f(a)));
                assert(s.insert(x).map(f).contains(f(a)) <==> s.map(f).insert(f(x)).contains(f(a)));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
