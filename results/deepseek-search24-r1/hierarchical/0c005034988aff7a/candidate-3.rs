use vstd::prelude::*;
fn main() {}
verus! {

proof fn godel_subgoal_0<A>(s: Set<A>, t: Set<A>)
    requires
        forall|a: A| s.contains(a) <==> t.contains(a),
    ensures
        s == t,
{
    assert(s =~= t);
}

proof fn godel_subgoal_1<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A, y: B)
    ensures
        s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y),
{
    assert(s.insert(x).map(f).contains(y) <==>
        (exists|a: A| (a == x || s.contains(a)) && f(a) == y));
    assert(s.map(f).insert(f(x)).contains(y) <==>
        ((exists|a: A| s.contains(a) && f(a) == y) || f(x) == y));

    assert((exists|a: A| (a == x || s.contains(a)) && f(a) == y) ==>
        ((exists|a: A| s.contains(a) && f(a) == y) || f(x) == y)) by {
        if (exists|a: A| (a == x || s.contains(a)) && f(a) == y) {
            let a: A = choose|a: A| (a == x || s.contains(a)) && f(a) == y;
            assert((a == x || s.contains(a)) && f(a) == y);
            if a == x {
                assert(f(x) == y);
            } else {
                assert(s.contains(a) && f(a) == y);
                assert(exists|b: A| s.contains(b) && f(b) == y);
            }
        }
    };

    assert(((exists|a: A| s.contains(a) && f(a) == y) || f(x) == y) ==>
        (exists|a: A| (a == x || s.contains(a)) && f(a) == y)) by {
        if (exists|a: A| s.contains(a) && f(a) == y) {
            let a: A = choose|a: A| s.contains(a) && f(a) == y;
            assert(s.contains(a) && f(a) == y);
            assert((a == x || s.contains(a)) && f(a) == y);
            assert(exists|b: A| (b == x || s.contains(b)) && f(b) == y);
        } else if f(x) == y {
            assert((x == x || s.contains(x)) && f(x) == y);
            assert(exists|a: A| (a == x || s.contains(a)) && f(a) == y);
        }
    };

    assert((exists|a: A| (a == x || s.contains(a)) && f(a) == y) <==>
        ((exists|a: A| s.contains(a) && f(a) == y) || f(x) == y));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
