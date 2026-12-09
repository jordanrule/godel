use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    reveal(Set::insert);
    assert forall|y: A| s.insert(x).map(f).contains(f(y)) <==> s.map(f).insert(f(x)).contains(f(y)) by {
        assert(s.insert(x).map(f).contains(f(y)) <==> s.contains(y) && y != x || s.contains(y) && y == x) by {
            reveal(Set::map);
            reveal(Set::insert);
            assert(s.insert(x).contains(y) <==> s.contains(y) || y == x);
        };
        assert(s.map(f).insert(f(x)).contains(f(y)) <==> s.map(f).contains(f(y)) || f(y) == f(x)) by {
            reveal(Set::insert);
            assert(s.map(f).contains(f(y)) <==> s.contains(y));
        };
        assert(s.contains(y) && y != x || s.contains(y) && y == x <==> s.contains(y) && y == x || s.contains(y) && y != x);
        assert(s.contains(y) && y == x <==> s.contains(y) && y == x);
        assert(s.contains(y) && y != x <==> s.contains(y) && y != x);
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
