use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    reveal(Set::map);
    assert forall|y: B| #[trigger] s.insert(x).map(f).contains(y) <==> s.map(f).insert(f(x)).contains(y) by {
        assert(s.insert(x).map(f).contains(y) <==> exists|a: A| a in s.insert(x) && f(a) == y) by {
            reveal(Set::map);
        }
        assert(s.map(f).insert(f(x)).contains(y) <==> exists|a: A| a in s && f(a) == y || f(x) == y) by {
            reveal(Set::map);
        }
        assert(exists|a: A| a in s.insert(x) && f(a) == y <==> exists|a: A| a in s && f(a) == y || f(x) == y) by {
            assert forall|a: A| #[trigger] a in s.insert(x) && f(a) == y ==> a in s && f(a) == y || f(x) == y by {
                if a == x {
                    assert(f(x) == y);
                } else {
                    assert(a in s);
                }
            }
            assert forall|a: A| #[trigger] a in s && f(a) == y || f(x) == y ==> a in s.insert(x) && f(a) == y by {
                if a == x {
                    assert(f(x) == y);
                } else {
                    assert(a in s);
                }
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!
