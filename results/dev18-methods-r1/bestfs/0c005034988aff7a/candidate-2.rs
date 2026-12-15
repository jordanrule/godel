use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x))) by {
        assert forall|b: B| s.insert(x).map(f).contains(b) <==> s.map(f).insert(f(x)).contains(b) by {
            assert forall|a: A| a in s.insert(x) ==> f(a) == b implies a in s || a == x && f(x) == b by {
                if a in s {
                    assert(f(a) == b);
                } else {
                    assert(a == x && f(x) == b);
                }
            };
            assert forall|a: A| a in s && f(a) == b implies a in s.insert(x) by {
                assert(a in s);
            };
            assert(s.insert(x).map(f).contains(b) <==> s.map(f).insert(f(x)).contains(b));
        }
    }
}

} // verus!
