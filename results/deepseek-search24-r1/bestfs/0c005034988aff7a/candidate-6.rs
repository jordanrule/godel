use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{

    assert forall|y: B| s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        if y == f(x) {
            assert(s.insert(x).contains(x));
            assert(s.insert(x).map(f).contains(f(x)));
            assert(s.map(f).insert(f(x)).contains(f(x)));
            assert(s.insert(x).map(f).contains(y));
            assert(s.map(f).insert(f(x)).contains(y));
        } else {
            assert(s.insert(x).map(f).contains(y) <==>
                (exists|a: A| ((a == x || s.contains(a)) && f(a) == y)));
            assert(s.map(f).insert(f(x)).contains(y) <==>
                (y == f(x) || (exists|a: A| s.contains(a) && f(a) == y)));
            assert((exists|a: A| ((a == x || s.contains(a)) && f(a) == y)) <==>
                (exists|a: A| s.contains(a) && f(a) == y));
            assert(s.insert(x).map(f).contains(y) <==>
                s.map(f).insert(f(x)).contains(y));
        }
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));

}

} // verus!
