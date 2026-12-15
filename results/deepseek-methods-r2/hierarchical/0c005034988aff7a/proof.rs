use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    requires true
    ensures
        forall|y: B|
            #[trigger] s.insert(x).map(f).contains(y)
                <==> s.map(f).insert(f(x)).contains(y),
{
    assert forall|y: B|
        #[trigger] s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y)
    by {
        if s.insert(x).map(f).contains(y) {
            assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
            let a: A = choose|a: A| s.insert(x).contains(a) && f(a) == y;
            assert(s.insert(x).contains(a) && f(a) == y);
            if a == x {
                assert(f(x) == y);
                assert(s.map(f).insert(f(x)).contains(f(x)));
                assert(s.map(f).insert(f(x)).contains(y));
            } else {
                assert(s.contains(a));
                assert(exists|b: A| s.contains(b) && f(b) == y);
                assert(s.map(f).contains(y));
                assert(s.map(f).insert(f(x)).contains(y));
            }
        }
        if s.map(f).insert(f(x)).contains(y) {
            if y == f(x) {
                assert(s.insert(x).contains(x));
                assert(exists|a: A| s.insert(x).contains(a) && f(a) == y);
                assert(s.insert(x).map(f).contains(y));
            } else {
                assert(s.map(f).contains(y));
                assert(exists|a: A| s.contains(a) && f(a) == y);
                let a: A = choose|a: A| s.contains(a) && f(a) == y;
                assert(s.contains(a) && f(a) == y);
                assert(s.insert(x).contains(a));
                assert(exists|b: A| s.insert(x).contains(b) && f(b) == y);
                assert(s.insert(x).map(f).contains(y));
            }
        }
    };
}

pub proof fn godel_subgoal_1<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    requires true
    ensures
        s.insert(x).map(f) =~= s.map(f).insert(f(x)),
{
    godel_subgoal_0(s, f, x);
    assert forall|y: B|
        #[trigger] s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y)
    by {
        assert(s.insert(x).map(f).contains(y)
            <==> s.map(f).insert(f(x)).contains(y));
    };
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert_ext<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    godel_subgoal_1(s, f, x);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    lemma_set_map_insert_ext(s, f, x);
    assert(s.insert(x).map(f) == s.map(f).insert(f(x)));
}

} // verus!
