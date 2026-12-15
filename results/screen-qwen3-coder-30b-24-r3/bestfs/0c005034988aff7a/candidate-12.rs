use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|a: A| a.in_set(s.insert(x)) && f(a) == y) by {
            reveal(Set::map);
        };
        assert(s.map(f).insert(f(x)).contains(y) <==> exists|a: A| a.in_set(s) && f(a) == y || f(x) == y) by {
            reveal(Set::insert);
            reveal(Set::map);
        };
        if s.insert(x).map(f).contains(y) {
            if exists|a: A| a.in_set(s) && f(a) == y {
                assert(y.in_set(s.map(f).insert(f(x))));
            } else {
                assert(f(x) == y);
                assert(y.in_set(s.map(f).insert(f(x))));
            }
        } else {
            if exists|a: A| a.in_set(s) && f(a) == y {
                assert(y.in_set(s.map(f)));
                assert(!y.in_set(s.map(f).insert(f(x))));
            } else {
                assert(f(x) != y);
                assert(!y.in_set(s.map(f).insert(f(x))));
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
