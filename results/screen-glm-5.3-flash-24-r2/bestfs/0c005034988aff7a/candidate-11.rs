use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_contains<A, B>(s: Set<A>, f: spec_fn(A) -> B, y: B)
    ensures
        s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) =~= y,
{
    assert(s.map(f).contains(y) <==> exists|a: A| s.contains(a) && f(a) =~= y);
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|y: B|
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        lemma_set_map_contains(s.insert(x), f, y);
        lemma_set_map_contains(s, f, y);
        if f(x) =~= y {
            assert(s.insert(x).contains(x));
            assert(exists|a: A| s.insert(x).contains(a) && f(a) =~= y);
            assert(s.insert(x).map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            assert forall|a: A|
                s.insert(x).contains(a) && f(a) =~= y <==> s.contains(a) && f(a) =~= y by {
                if s.insert(x).contains(a) && f(a) =~= y {
                    if a == x {
                        assert(f(x) =~= y);
                        assert(false);
                    }
                    assert(s.contains(a));
                }
            }
            assert(s.insert(x).map(f).contains(y) <==> s.map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y) <==> s.map(f).contains(y));
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
