use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y| #[trigger] s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        assert(s.insert(x).map(f).contains(f(y)) <==> s.map(f).contains(f(y)) && s.contains(x) ==> f(y) == f(x)) by {
            // Case analysis on whether y is x or not
            if y == x {
                assert(s.insert(x).map(f).contains(f(y)) == true);
                assert(s.map(f).insert(f(x)).contains(f(y)) == true);
                assert(s.map(f).contains(f(y)) == false);
                assert(s.contains(x) == true);
                assert(f(y) == f(x));
            } else {
                assert(s.insert(x).map(f).contains(f(y)) <==> s.contains(y));
                assert(s.contains(y) <==> s.map(f).contains(f(y)));
                assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)));
            }
        };
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
