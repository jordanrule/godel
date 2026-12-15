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
            decreases(0);
            assert(s.insert(x).map(f).contains(b) <==> exists|a: A| a in s.insert(x) && f(a) == b) by {
                reveal(Set::map);
            };
            assert(s.map(f).insert(f(x)).contains(b) <==> exists|a: A| a in s && f(a) == b || (a == x && f(x) == b)) by {
                reveal(Set::map);
            };
            if b == f(x) {
                assert(exists|a: A| a in s.insert(x) && f(a) == b <==> exists|a: A| a in s && f(a) == b || (a == x && f(x) == b));
            } else {
                assert(exists|a: A| a in s.insert(x) && f(a) == b <==> exists|a: A| a in s && f(a) == b);
            }
        }
    }
}

} // verus!