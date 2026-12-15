use vstd::prelude::*;
fn main() {}
verus! {

pub proof fn lemma_set_map_insert<A, B>(s: Set<A>, f: spec_fn(A) -> B, x: A)
    ensures
        s.insert(x).map(f) == s.map(f).insert(f(x)),
{
    assert forall|b: B| #[trigger] s.insert(x).map(f).contains(b) <==> s.map(f).insert(f(x)).contains(b) by {
        assert(s.insert(x).map(f).contains(b) <==> exists|a: A| a in s.insert(x) && f(a) == b) by {
            reveal(Set::map);
        }
        assert(s.map(f).insert(f(x)).contains(b) <==> exists|a: A| a in s && f(a) == b || (a == x && f(x) == b)) by {
            reveal(Set::insert);
            reveal(Set::map);
        }
        assert(exists|a: A| a in s.insert(x) && f(a) == b <==> exists|a: A| a in s && f(a) == b || (a == x && f(x) == b)) by {
            assert forall|a: A| a in s.insert(x) && f(a) == b implies a in s || a == x by {
                if !(a in s) {
                    assert(a == x);
                }
            }
            assert forall|a: A| a in s || a == x implies a in s.insert(x) by {
                if a == x {
                    assert(a in s.insert(x));
                }
            }
        }
    }
    assert(s.insert(x).map(f) =~= s.map(f).insert(f(x)));
}

} // verus!