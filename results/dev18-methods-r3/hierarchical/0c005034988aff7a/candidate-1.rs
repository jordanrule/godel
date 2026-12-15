use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn godel_subgoal_0<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        reveal(vstd::set_lib::SetSpec::map);
        assert forall|b: B| #[trigger] s.insert(x).map(f).contains(b) implies s.map(f).insert(f(x)).contains(b) by {
            assert(s.insert(x).map(f).contains(b) <==> exists|a: A| a in s.insert(x) && f(a) == b);
            assert(s.map(f).insert(f(x)).contains(b) <==> (f(x) == b || exists|a: A| a in s && f(a) == b));
            if s.insert(x).map(f).contains(b) {
                assert(exists|a: A| a in s.insert(x) && f(a) == b);
                if b == f(x) {
                    assert(s.map(f).insert(f(x)).contains(b));
                } else {
                    assert(exists|a: A| a in s && f(a) == b);
                    assert(s.map(f).insert(f(x)).contains(b));
                }
            } else {
                assert(!s.insert(x).map(f).contains(b));
                assert(!exists|a: A| a in s.insert(x) && f(a) == b);
                if b == f(x) {
                    assert(!s.map(f).insert(f(x)).contains(b));
                } else {
                    assert(!exists|a: A| a in s && f(a) == b);
                    assert(!s.map(f).insert(f(x)).contains(b));
                }
            }
        }
        assert forall|b: B| #[trigger] s.map(f).insert(f(x)).contains(b) implies s.insert(x).map(f).contains(b) by {
            assert(s.map(f).insert(f(x)).contains(b) <==> (f(x) == b || exists|a: A| a in s && f(a) == b));
            assert(s.insert(x).map(f).contains(b) <==> exists|a: A| a in s.insert(x) && f(a) == b);
            if s.map(f).insert(f(x)).contains(b) {
                if b == f(x) {
                    assert(s.insert(x).map(f).contains(b));
                } else {
                    assert(exists|a: A| a in s && f(a) == b);
                    assert(s.insert(x).map(f).contains(b));
                }
            } else {
                assert(!s.map(f).insert(f(x)).contains(b));
                if b == f(x) {
                    assert(!s.insert(x).map(f).contains(b));
                } else {
                    assert(!exists|a: A| a in s && f(a) == b);
                    assert(!s.insert(x).map(f).contains(b));
                }
            }
        }
    }
}

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
}

} // verus!
